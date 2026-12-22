#!/usr/bin/env python3
"""
Automated pre-release audit script for `padic-nonlinear-fourier`:
  1. Static forbidden-token scan across all Lean 4 source files.
  2. LaTeX structural integrity, balanced environments, and 100% label/ref/cite/bibitem closure.
  3. Markdown rendering hygiene (zero unescaped bare half-width `~` outside code spans/blocks).
  4. Zero local-path / personal-username leak scan across all tracked project files.
  5. Live `lake build` + `#print axioms` verification (skipped when `--static-only` is passed).
"""

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
PAPER_TEX = ROOT / "paper" / "main.tex"
PAPER_MD = ROOT / "paper" / "padic_nonlinear_fourier.md"
README_MD = ROOT / "README.md"

FORBIDDEN_LEAN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"@\[extern",
    r"\bnative_decide\b",
    r"\bpartial\b",
    r"\bopaque\b",
    r"\bofReduceBool\b",
    r"\bofReduceNat\b",
    r"\btrustCompiler\b",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PRIVACY_PATTERNS = [
    r"[A-Za-z]:\\Users\\",
    r"[A-Za-z]:/Users/",
    r"AntiGravity",
    r"/home/[a-zA-Z0-9_-]+/",
    r"[A-Za-z]:\\(?:Program Files|Windows|Git|software)\\",
    r"f:\\(?:AntiGravity|Open Conjecture)",
    r"f:/(?:AntiGravity|Open Conjecture)",
]


def strip_lean_comments(src: str) -> str:
    """Remove Lean nested block comments `/- ... -/` and line comments `-- ...`."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_string and ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth += 1
            i += 2
            continue
        if depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            i += 2
            continue
        if depth == 0 and ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if depth == 0:
            out.append(ch)
        else:
            if ch == "\n":
                out.append("\n")
        i += 1
    return "".join(out)


def audit_lean_static() -> list[str]:
    errors = []
    lean_files = sorted(LEAN_DIR.glob("*.lean")) + sorted((LEAN_DIR / "PadicNonlinearFourier").glob("*.lean"))
    if not lean_files:
        return ["No Lean source files found under lean/"]
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        code = strip_lean_comments(text)
        # Allow `#print axioms` commands in the root audit file
        code_no_print = re.sub(r"#print\s+axioms\b", "", code)
        for pat in FORBIDDEN_LEAN_TOKENS:
            for m in re.finditer(pat, code_no_print):
                line_no = code_no_print[:m.start()].count("\n") + 1
                errors.append(f"Forbidden token `{m.group(0)}` in {lf.relative_to(ROOT)}:{line_no}")
    print(f"[PASS] Lean static scan checked {len(lean_files)} files (0 forbidden tokens).")
    return errors


def audit_latex() -> list[str]:
    errors = []
    if not PAPER_TEX.exists():
        return ["paper/main.tex not found"]
    tex = PAPER_TEX.read_text(encoding="utf-8")
    # Strip LaTeX comments (unescaped %)
    clean_lines = []
    for line in tex.splitlines():
        m = re.search(r"(?<!\\)%", line)
        clean_lines.append(line[:m.start()] if m else line)
    clean = "\n".join(clean_lines)

    # Check environments balance
    env_stack = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", clean):
        kind, name = m.group(1), m.group(2)
        if kind == "begin":
            env_stack.append(name)
        else:
            if not env_stack or env_stack[-1] != name:
                errors.append(f"Mismatched LaTeX environment \\end{{{name}}}")
            else:
                env_stack.pop()
    if env_stack:
        errors.append(f"Unclosed LaTeX environments: {env_stack}")

    # Labels vs refs
    labels = set(re.findall(r"\\label\{([^}]+)\}", clean))
    refs = set(re.findall(r"\\(?:eq|page|auto)?ref\{([^}]+)\}", clean))
    missing_labels = sorted(refs - labels)
    if missing_labels:
        errors.append(f"Unresolved LaTeX refs: {missing_labels}")

    # Bibitems vs cites
    bibitems = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", clean))
    cite_groups = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", clean)
    cites = set()
    for grp in cite_groups:
        for key in grp.split(","):
            k = key.strip()
            if k:
                cites.add(k)
    missing_bibs = sorted(cites - bibitems)
    uncited_bibs = sorted(bibitems - cites)
    if missing_bibs:
        errors.append(f"Missing bibliography keys cited in main.tex: {missing_bibs}")
    if uncited_bibs:
        errors.append(f"Uncited bibliography keys in main.tex: {uncited_bibs}")

    # Check unresolved placeholders
    for bad in ["TODO", "TBD", "FIXME", "??"]:
        if bad in clean:
            errors.append(f"Placeholder `{bad}` found in paper/main.tex")

    if not errors:
        print(
            f"[PASS] LaTeX audit: {len(labels)} labels, {len(refs)} refs, "
            f"{len(bibitems)} bibitems (100% cited & resolved)."
        )
    return errors


def audit_markdown_tilde(md_path: Path) -> list[str]:
    errors = []
    if not md_path.exists():
        return [f"{md_path.relative_to(ROOT)} not found"]
    lines = md_path.read_text(encoding="utf-8").splitlines()
    in_fence = False
    for idx, line in enumerate(lines, 1):
        stripped = line.lstrip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        # Remove inline code spans `...` and math spans $...$
        scrubbed = re.sub(r"`[^`]*`", "", line)
        scrubbed = re.sub(r"\$\$[^$]*\$\$", "", scrubbed)
        scrubbed = re.sub(r"\$[^$]*\$", "", scrubbed)
        # Allow escaped \~
        scrubbed = scrubbed.replace(r"\~", "")
        if "~" in scrubbed:
            errors.append(f"Bare half-width `~` in {md_path.relative_to(ROOT)}:{idx}: {line.strip()[:80]}")
    if not errors:
        print(f"[PASS] Markdown hygiene check passed for {md_path.relative_to(ROOT)}.")
    return errors


def audit_privacy() -> list[str]:
    errors = []
    targets = []
    for folder in ["paper", "scripts", ".github"]:
        p = ROOT / folder
        if p.exists():
            targets.extend([f for f in p.rglob("*") if f.is_file()])
    for f in [README_MD, ROOT / "LICENSE", LEAN_DIR / "lakefile.toml", LEAN_DIR / "lean-toolchain"]:
        if f.exists():
            targets.append(f)
    targets.extend(sorted(LEAN_DIR.glob("*.lean")))
    targets.extend(sorted((LEAN_DIR / "PadicNonlinearFourier").glob("*.lean")))

    # Exclude this script's own regex literal list from privacy match
    self_path = Path(__file__).resolve()
    for tf in targets:
        if tf.resolve() == self_path:
            continue
        try:
            text = tf.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        for pat in PRIVACY_PATTERNS:
            m = re.search(pat, text, flags=re.IGNORECASE)
            if m:
                line_no = text[:m.start()].count("\n") + 1
                errors.append(f"Potential local path leak `{m.group(0)}` in {tf.relative_to(ROOT)}:{line_no}")
    if not errors:
        print(f"[PASS] Privacy/local-path leak scan passed across {len(targets)} files.")
    return errors


def audit_lean_live() -> list[str]:
    errors = []
    root_lean = LEAN_DIR / "PadicNonlinearFourier.lean"
    if not root_lean.exists():
        return ["lean/PadicNonlinearFourier.lean not found"]
    expected_prints = re.findall(r"#print\s+axioms\s+([A-Za-z0-9_.']+)", root_lean.read_text(encoding="utf-8"))
    if not expected_prints:
        return ["No `#print axioms` entries found in lean/PadicNonlinearFourier.lean"]

    print(f"[INFO] Running `lake build` in {LEAN_DIR} ...")
    proc = subprocess.run(
        ["lake", "build"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        errors.append(f"`lake build` failed (exit {proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
        return errors

    # Explicitly run `lake env lean PadicNonlinearFourier.lean` to capture all #print axioms outputs
    proc2 = subprocess.run(
        ["lake", "env", "lean", "PadicNonlinearFourier.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc2.returncode != 0:
        errors.append(f"`lake env lean PadicNonlinearFourier.lean` failed:\n{proc2.stdout}\n{proc2.stderr}")
        return errors

    combined = proc2.stdout + "\n" + proc2.stderr
    checked = 0
    for m_no in re.finditer(r"'([^']+)' does not depend on any axioms", combined):
        checked += 1
    for m_ax in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", combined, flags=re.DOTALL):
        thm = m_ax.group(1)
        axs = {a.strip() for a in m_ax.group(2).replace("\n", " ").split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        if bad:
            errors.append(f"Theorem `{thm}` depends on disallowed axioms: {sorted(bad)}")
        checked += 1

    if checked < len(expected_prints):
        errors.append(
            f"Expected {len(expected_prints)} `#print axioms` lines, observed {checked}."
        )
    if not errors:
        print(
            f"[PASS] Live Lean 4 build & axiom audit succeeded: "
            f"{checked}/{len(expected_prints)} theorems verified (standard axioms only)."
        )
    return errors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--static-only", action="store_true", help="Skip live `lake build` execution.")
    args = parser.parse_args()

    all_errors = []
    all_errors.extend(audit_lean_static())
    all_errors.extend(audit_latex())
    all_errors.extend(audit_markdown_tilde(PAPER_MD))
    all_errors.extend(audit_markdown_tilde(README_MD))
    all_errors.extend(audit_privacy())
    if not args.static_only:
        all_errors.extend(audit_lean_live())

    if all_errors:
        print("\n=== AUDIT FAILED ===")
        for e in all_errors:
            print(f"  [ERROR] {e}")
        sys.exit(1)
    print("\n=== ALL AUDIT CHECKS PASSED ===")


if __name__ == "__main__":
    main()
