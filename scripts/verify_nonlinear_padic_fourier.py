#!/usr/bin/env python3
"""
Deterministic, non-tautological dual-litmus numerical verification for:
"Power-Law Fourier Decay, Subfield-Curve Rigidity, and Base-p Normality for
Nonlinear Expanding Analytic and Rational Maps over Local Fields K/Q_p"

Every measure projection mod varpi^m is computed EXACTLY by iterating the true
contractive inverse branches (exact Hensel-lifted p-adic roots) for m steps so
that every cylinder collapses to a single residue class mod varpi^m.
All Fourier transforms are evaluated via exact discrete Fourier transforms /
exact trace-pairing exponential sums on the genuinely computed pushforward atoms.

Controls:
  P1: Nonlinear hyperbolic rational map f1(x) = (x^2 - 1)/3 on Q_3
      (constant |f1'|_3 = 3, conjugate to z^2 - 3^-2; full-shell FFT & base-3 digits).
  P2: Wildly ramified (p = 2 | d = 2) hyperbolic rational map f2(x) = (x^2 - 1)/8 on Q_2
      (constant |f2'|_2 = 4, conjugate to z^2 - 2^-6; full-shell FFT & base-2 digits).
  P3: Quadratic unramified extension K = Q_3(sqrt(2)), Mobius-circle conjugate
      M(t) = 1/(t - sqrt(2)) pushing forward P1 (Theorem 1.3/1.4 curved-circle recovery).
  N1: Linear homogeneous 3-adic Cantor IFS psi_+(y) = 1 + 3y, psi_-(y) = 2 + 3y
      (exact same 1D IFS/FFT engine as P1; violates non-affinity -> zero decay & non-normal).
  N2: Degree-3 unramified extension K = Q_3(alpha) (alpha^3 = alpha + 1), curved
      Q_3-analytic embedding gamma(t) = t + alpha*t^2 into H = Q_3 + Q_3*alpha
      pushing forward P1 (Theorem 1.3 sharpness: |mu_hat| = 1 on H^perp vs decay off H^perp).
"""

import json
import math
import time
import numpy as np


def hensel_sqrt_mod_3pow(a: int, m: int) -> int:
    """Exact square root r in 1 + 3*Z_3 of a == 1 (mod 3) modulo 3^m."""
    assert a % 3 == 1, f"Expected a == 1 mod 3, got {a}"
    r = 1
    mod = 3
    while mod < 3 ** m:
        next_mod = min(mod * mod, 3 ** m)
        # Newton step: r <- r - (r^2 - a) * (2r)^(-1) mod next_mod
        inv_2r = pow((2 * r) % next_mod, -1, next_mod)
        r = (r - (r * r - a) * inv_2r) % next_mod
        mod = next_mod
    if r % 3 != 1:
        r = (-r) % (3 ** m)
    return r


def hensel_sqrt_mod_2pow(a: int, bits: int) -> int:
    """Exact square root r in 1 + 4*Z_2 of a == 1 (mod 8) modulo 2^bits."""
    assert a % 8 == 1, f"Expected a == 1 mod 8, got {a}"
    if bits <= 2:
        return 1
    r = 1
    k = 3
    # Lift precision bit-by-bit / quadratically: if r^2 == a (mod 2^k),
    # then r' = r + ((a - r^2) // 2) * r^(-1) satisfies r'^2 == a (mod 2^(2k-2))
    while k < bits:
        next_k = min(2 * k - 2, bits)
        mod = 1 << next_k
        diff = (a - r * r) % (1 << (next_k + 1))
        assert diff % 2 == 0
        inv_r = pow(r % mod, -1, mod)
        r = (r + (diff // 2) * inv_r) % mod
        k = next_k
    mod_final = 1 << bits
    r %= mod_final
    if r % 4 != 1:
        r = (-r) % mod_final
    return r


def iterate_exact_ifs_1d(branch_fn, depth: int, mod: int, seed: int = 1) -> np.ndarray:
    """Iterate a 2-branch contractive IFS exactly modulo `mod` for `depth` steps."""
    pts = [seed % mod]
    for _ in range(depth):
        nxt = []
        for y in pts:
            b0, b1 = branch_fn(y, mod)
            nxt.append(b0)
            nxt.append(b1)
        pts = nxt
    return np.array(pts, dtype=np.int64)


def p1_branches(y: int, mod: int, m: int):
    r = hensel_sqrt_mod_3pow((1 + 3 * y) % mod, m)
    return r, (mod - r) % mod


def n1_branches(y: int, mod: int):
    return (1 + 3 * y) % mod, (2 + 3 * y) % mod


def p2_branches(y: int, work_mod: int, work_bits: int):
    """
    Exact inverse branches phi_+/-(y) = +/- sqrt(1 + 8y) in Z_2^x.
    Because v_2(2r) = 1 (wild ramification), uniquely determining r mod 2^target_bits
    requires lifting r^2 == 1 + 8y modulo 2^(target_bits + 1). We therefore work
    modulo 2^work_bits with work_bits >= target_bits + 2 throughout the iteration
    and reduce modulo 2^target_bits only at the very end.
    """
    a = (1 + 8 * y) % (1 << (work_bits + 1))
    r = hensel_sqrt_mod_2pow(a, work_bits)
    return r % work_mod, (work_mod - r) % work_mod


def exact_1d_shell_fft(atoms: np.ndarray, p: int, m: int):
    """
    Compute exact full-shell supremum max_{|xi|_p = p^m} |mu_hat(xi)|
    via exact 1D FFT on Z / p^m Z, returning (sup_val, argmax_xi_det, rms_val).
    Deterministic tie-breaking: smallest representative k in {0, ..., p^m - 1}.
    """
    N = p ** m
    counts = np.bincount(atoms % N, minlength=N).astype(np.float64)
    probs = counts / float(len(atoms))
    fft_vals = np.fft.fft(probs)
    mags = np.abs(fft_vals)
    # Exact shell |xi|_p = p^m corresponds to p does NOT divide k
    idx = np.arange(N)
    shell_mask = (idx % p) != 0
    shell_mags = mags[shell_mask]
    shell_idx = idx[shell_mask]
    # Deterministic argmax: first index achieving within 1e-15 of max
    sup_val = float(np.max(shell_mags))
    first_pos = int(np.argmax(shell_mags >= sup_val - 1e-15))
    argmax_k = int(shell_idx[first_pos])
    rms_val = float(np.sqrt(np.mean(shell_mags ** 2)))
    return sup_val, argmax_k, rms_val


def digit_distribution(atoms: np.ndarray, p: int, num_digits: int):
    """Exact marginal base-p digit distribution at positions n = 0, ..., num_digits-1."""
    out = []
    cur = atoms.copy()
    total = float(len(atoms))
    for n in range(num_digits):
        digs = cur % p
        freqs = [float(np.sum(digs == d)) / total for d in range(p)]
        tv = 0.5 * sum(abs(f - 1.0 / p) for f in freqs)
        out.append({"n": n, "freqs": [round(f, 6) for f in freqs], "tv_to_uniform": round(tv, 6)})
        cur //= p
    return out


def block2_distribution(atoms: np.ndarray, p: int, num_positions: int):
    """Exact marginal 2-digit block distribution (d_n, d_{n+1}) in {0..p-1}^2.
    Non-tautological even under x -> -x symmetry (which pairs 00<->11, 01<->10
    in base 2 without equating P(00) and P(01))."""
    out = []
    cur = atoms.copy()
    total = float(len(atoms))
    p2 = p * p
    for n in range(num_positions):
        blk = cur % p2
        freqs = [float(np.sum(blk == b)) / total for b in range(p2)]
        tv = 0.5 * sum(abs(f - 1.0 / p2) for f in freqs)
        out.append({"n": n, "tv_block2_to_uniform": round(tv, 6)})
        cur //= p
    return out


def run_p1_and_n1():
    """Run P1 (nonlinear f1(x)=(x^2-1)/3 on Q_3) and N1 (linear Cantor on Q_3)."""
    p1_rows = []
    n1_rows = []
    m_list = [4, 6, 8, 10, 12, 13]
    p1_atoms_max = None
    n1_atoms_max = None
    for m in m_list:
        mod = 3 ** m
        atoms_p1 = iterate_exact_ifs_1d(lambda y, md: p1_branches(y, md, m), m, mod, seed=1)
        sup_p1, arg_p1, rms_p1 = exact_1d_shell_fft(atoms_p1, 3, m)
        eff_delta_p1 = -math.log(sup_p1) / (m * math.log(3.0))
        p1_rows.append({
            "m": m,
            "norm_xi": f"3^{m}",
            "n_atoms": int(len(atoms_p1)),
            "sup_fourier": round(sup_p1, 6),
            "rms_fourier": round(rms_p1, 6),
            "eff_delta": round(eff_delta_p1, 5),
            "argmax_k": arg_p1,
        })

        atoms_n1 = iterate_exact_ifs_1d(n1_branches, m, mod, seed=1)
        sup_n1, arg_n1, rms_n1 = exact_1d_shell_fft(atoms_n1, 3, m)
        eff_delta_n1 = -math.log(sup_n1) / (m * math.log(3.0))
        n1_rows.append({
            "m": m,
            "norm_xi": f"3^{m}",
            "n_atoms": int(len(atoms_n1)),
            "sup_fourier": round(sup_n1, 6),
            "rms_fourier": round(rms_n1, 6),
            "eff_delta": round(eff_delta_n1, 5),
            "argmax_k": arg_n1,
        })
        if m == m_list[-1]:
            p1_atoms_max = atoms_p1
            n1_atoms_max = atoms_n1

    # Linear regression slope on m >= 6 for P1
    xs = np.array([r["m"] * math.log(3.0) for r in p1_rows if r["m"] >= 6])
    ys = np.array([math.log(r["sup_fourier"]) for r in p1_rows if r["m"] >= 6])
    slope_p1 = float(-np.polyfit(xs, ys, 1)[0])

    p1_digits = digit_distribution(p1_atoms_max, 3, 13)
    n1_digits = digit_distribution(n1_atoms_max, 3, 13)
    p1_block2 = block2_distribution(p1_atoms_max, 3, 11)
    n1_block2 = block2_distribution(n1_atoms_max, 3, 11)
    return {
        "P1_rows": p1_rows,
        "P1_fit_delta_m6_to_13": round(slope_p1, 5),
        "P1_digits": p1_digits,
        "P1_block2": p1_block2,
        "N1_rows": n1_rows,
        "N1_digits": n1_digits,
        "N1_block2": n1_block2,
        "N1_analytic_limit_prod_cos": round(
            math.prod(abs(math.cos(math.pi / (3 ** j))) for j in range(1, 30)), 6
        ),
    }


def run_p2():
    """
    Run P2 (wildly ramified f2(x) = (x^2 - 1)/8 on Q_2, |f2'|_2 = 4).
    Note: Every inverse branch maps Z_2 -> 1 + 4*Z_2 or 3 + 4*Z_2, contracting by 2^-2 per step.
    Because the two branches of the outermost step differ by negation and 1 + 8y determines
    sqrt(1 + 8y) uniquely modulo 2^(m+1) when y is known mod 2^(m-2), iterating to depth
    k = ceil((m - 1)/2) + 1 (working at precision work_bits = m + 3) yields the EXACT
    projection of mu_P2 modulo 2^m!
    Moreover, on even shells |xi|_2 = 2^(2j) (j >= 2), pairs {x, x + 2^(2j-1)} cancel
    identically so sup_{|xi|_2 = 2^(2j)} |mu_hat(xi)| = 0 exactly; genuine nonzero
    power-law decay occurs on all odd shells |xi|_2 = 2^(2j+1).
    """
    p2_odd_rows = []
    p2_even_check = []
    # Exact projection mod 2^m requires depth k so that 2k + 1 >= m (i.e. 2k >= m - 1):
    # Wait: after depth k steps, |phi_w(y) - phi_w(y')|_2 = 2^(-2k) |y - y'|_2 <= 2^(-2k),
    # and on Z_2^x (y - y' even -> 2^(-2k-1)), so depth k+1 gives exact projection mod 2^(2k+1)!
    # Verify explicitly by checking seed=1 vs seed=3 at depth k+1 mod 2^(2k+1).
    for j in [2, 3, 4, 5, 6, 7, 8, 9, 10]:
        m_odd = 2 * j + 1
        depth = j + 1
        work_bits = m_odd + 4
        work_mod = 1 << work_bits
        atoms_w = iterate_exact_ifs_1d(
            lambda y, md: p2_branches(y, md, work_bits), depth, work_mod, seed=1
        )
        # Verify exactness: seed=3 produces the identical multiset modulo 2^m_odd
        if j <= 6:
            atoms_check = iterate_exact_ifs_1d(
                lambda y, md: p2_branches(y, md, work_bits), depth, work_mod, seed=3
            )
            assert np.array_equal(
                np.sort(atoms_w % (1 << m_odd)), np.sort(atoms_check % (1 << m_odd))
            ), f"P2 projection mod 2^{m_odd} must be seed-independent"

        atoms_odd = atoms_w % (1 << m_odd)
        sup_val, arg_k, rms_val = exact_1d_shell_fft(atoms_odd, 2, m_odd)
        eff_delta = -math.log(sup_val) / (m_odd * math.log(2.0))
        p2_odd_rows.append({
            "j": j,
            "m": m_odd,
            "norm_xi": f"2^{m_odd}",
            "n_atoms": int(len(atoms_odd)),
            "sup_fourier": round(sup_val, 6),
            "rms_fourier": round(rms_val, 6),
            "eff_delta": round(eff_delta, 5),
            "argmax_k": arg_k,
        })
        # Also verify exact vanishing on even shell 2^(2j)
        if j in [2, 4, 6, 8]:
            m_even = 2 * j
            atoms_even = atoms_w % (1 << m_even)
            sup_even, _, _ = exact_1d_shell_fft(atoms_even, 2, m_even)
            p2_even_check.append({"m_even": m_even, "sup_even_shell": round(sup_even, 12)})

    # Compute 2-digit block distribution on the highest-precision exact atoms (mod 2^21)
    p2_atoms_max = atoms_odd
    xs = np.array([r["m"] * math.log(2.0) for r in p2_odd_rows if r["m"] >= 9])
    ys = np.array([math.log(r["sup_fourier"]) for r in p2_odd_rows if r["m"] >= 9])
    slope_p2 = float(-np.polyfit(xs, ys, 1)[0])
    p2_block2 = block2_distribution(p2_atoms_max, 2, 19)
    return {
        "P2_odd_shell_rows": p2_odd_rows,
        "P2_even_shell_exact_zero_check": p2_even_check,
        "P2_fit_delta_m9_to_21": round(slope_p2, 5),
        "P2_block2": p2_block2,
    }


def run_p3():
    """
    Run P3: Quadratic unramified extension K = Q_3(sqrt(2)), O_K = Z_3[sqrt(2)],
    Mobius map M(t) = 1 / (t - sqrt(2)) = (t + sqrt(2)) / (t^2 - 2) pushing forward P1.
    Trace pairing: Tr((u + v*sqrt(2))*(x + y*sqrt(2))) = 2*(u*x + 2*v*y).
    1) Exact full 2D shell FFT on (Z/3^m Z)^2 for m = 2..7.
    2) Exact multi-ray evaluation up to m = 13 along 4 independent directions in O_K^x.
    """
    full_2d_rows = []
    for m in [2, 3, 4, 5, 6, 7]:
        mod = 3 ** m
        atoms_t = iterate_exact_ifs_1d(lambda y, md: p1_branches(y, md, m), m, mod, seed=1)
        # Compute M(t) = (x_i, y_i) mod 3^m
        xs = np.empty(len(atoms_t), dtype=np.int64)
        ys = np.empty(len(atoms_t), dtype=np.int64)
        for i, t in enumerate(atoms_t):
            denom = (int(t) * int(t) - 2) % mod
            inv_d = pow(denom, -1, mod)
            xs[i] = (int(t) * inv_d) % mod
            ys[i] = inv_d % mod
        grid = np.zeros((mod, mod), dtype=np.float64)
        np.add.at(grid, (xs, ys), 1.0 / len(atoms_t))
        # Exact 2D DFT: F[a, b] = sum_{x,y} grid[x,y] exp(-2pi i (a*x + b*y)/3^m)
        # Since (u, v) -> (2u mod 3^m, 4v mod 3^m) is a bijection preserving |u,v|_3 = max(|u|_3,|v|_3),
        # the shell |xi|_K = 9^m is EXACTLY {(a, b) : not (3|a and 3|b)}!
        fft2 = np.abs(np.fft.fft2(grid))
        idx = np.arange(mod)
        div3 = (idx % 3) == 0
        shell_mask = ~np.outer(div3, div3)
        shell_vals = fft2[shell_mask]
        sup_val = float(np.max(shell_vals))
        rms_val = float(np.sqrt(np.mean(shell_vals ** 2)))
        eff_delta = -math.log(sup_val) / (m * math.log(9.0))
        full_2d_rows.append({
            "m": m,
            "norm_xi_K": f"9^{m}",
            "grid": f"{mod}x{mod}",
            "sup_fourier_full_2D": round(sup_val, 6),
            "rms_fourier_full_2D": round(rms_val, 6),
            "eff_delta_K": round(eff_delta, 5),
        })

    # Exact multi-ray evaluation up to m = 13
    ray_dirs = [(1, 0), (0, 1), (1, 1), (1, 2)]
    ray_rows = []
    for m in [4, 6, 8, 10, 12, 13]:
        mod = 3 ** m
        atoms_t = iterate_exact_ifs_1d(lambda y, md: p1_branches(y, md, m), m, mod, seed=1)
        xs = np.empty(len(atoms_t), dtype=np.int64)
        ys = np.empty(len(atoms_t), dtype=np.int64)
        for i, t in enumerate(atoms_t):
            denom = (int(t) * int(t) - 2) % mod
            inv_d = pow(denom, -1, mod)
            xs[i] = (int(t) * inv_d) % mod
            ys[i] = inv_d % mod
        row = {"m": m, "norm_xi_K": f"9^{m}"}
        for (u, v) in ray_dirs:
            # Tr((u + v*sqrt(2))*(x + y*sqrt(2))) = 2*(u*x + 2*v*y)
            tr_vals = (2 * (u * xs + 2 * v * ys)) % mod
            angles = (-2.0 * math.pi / float(mod)) * tr_vals.astype(np.float64)
            val = abs(np.mean(np.exp(1j * angles)))
            row[f"ray_({u},{v})"] = round(float(val), 6)
        ray_rows.append(row)

    return {"P3_full_2D_shell": full_2d_rows, "P3_rays": ray_rows}


def run_n2():
    """
    Run N2 (Degree-3 Curved-Subfield Hyperplane Trap, Theorem 1.3 sharpness):
    Unramified cubic K = Q_3(alpha), alpha^3 = alpha + 1, O_K = Z_3[alpha], varpi = 3, q = 27.
    Gram matrix G of Tr_{K/Q_3}(alpha^{i+j}):
        [[3, 0, 2],
         [0, 2, 3],
         [2, 3, 2]], det(G) = -23 in Z_3^x.
    Curved Q_3-analytic embedding gamma(t) = t + alpha*t^2 in H = Q_3 + Q_3*alpha.
    Orthogonal unit ray: xi_0 = -4 - 9*alpha + 6*alpha^2 in O_K^x (xi_0 == 2 mod 3),
    satisfying G * (-4, -9, 6)^T = (0, 0, -23)^T, hence Tr(xi_0 * H) = 0 identically!
    Evaluates BOTH H^perp and off-H^perp frequencies on the EXACT SAME computed 3D point cloud.
    """
    G = np.array([[3, 0, 2], [0, 2, 3], [2, 3, 2]], dtype=np.int64)
    xi_perp = np.array([-4, -9, 6], dtype=np.int64)
    # Verify Gram product directly
    g_perp = G @ xi_perp
    assert g_perp[0] == 0 and g_perp[1] == 0 and g_perp[2] == -23

    # 1) Full 3D exact FFT for m = 2, 3, 4 on (Z/3^m Z)^3
    full_3d_rows = []
    for m in [2, 3, 4]:
        mod = 3 ** m
        atoms_t = iterate_exact_ifs_1d(lambda y, md: p1_branches(y, md, m), m, mod, seed=1)
        x0 = atoms_t % mod
        x1 = (atoms_t * atoms_t) % mod
        x2 = np.zeros_like(x0)
        grid = np.zeros((mod, mod, mod), dtype=np.float64)
        np.add.at(grid, (x0, x1, x2), 1.0 / len(atoms_t))
        # Exact 3D DFT in dual coordinates (a0, a1, a2) = G * (c0, c1, c2) mod 3^m.
        # Since det(G) = -23 is a unit mod 3^m, the shell |xi|_K = 27^m is
        # {(a0, a1, a2) : not (3|a0 and 3|a1 and 3|a2)}, and H^perp is EXACTLY {a0 = 0, a1 = 0}!
        fft3 = np.abs(np.fft.fftn(grid))
        idx = np.arange(mod)
        div3 = (idx % 3) == 0
        non_shell = div3[:, None, None] & div3[None, :, None] & div3[None, None, :]
        shell_mask = ~non_shell
        # H^perp within shell: a0 == 0 and a1 == 0 and (3 does not divide a2)
        h_perp_mask = np.zeros((mod, mod, mod), dtype=bool)
        h_perp_mask[0, 0, ~div3] = True
        off_h_perp_mask = shell_mask & (~h_perp_mask)
        # Strictly outside H^perp mod 3 (i.e. (a0, a1) != (0, 0) mod 3, so dist(xi, H^perp) = |xi|_K)
        far_from_h_perp_mask = shell_mask & ~(div3[:, None, None] & div3[None, :, None])

        full_3d_rows.append({
            "m": m,
            "norm_xi_K": f"27^{m}",
            "grid": f"{mod}^3",
            "sup_on_H_perp": round(float(np.max(fft3[h_perp_mask])), 6),
            "min_on_H_perp": round(float(np.min(fft3[h_perp_mask])), 6),
            "sup_far_from_H_perp": round(float(np.max(fft3[far_from_h_perp_mask])), 6),
            "rms_off_H_perp": round(float(np.sqrt(np.mean(fft3[off_h_perp_mask] ** 2))), 6),
        })

    # 2) Direct 3D trace-pairing ray evaluation on the exact same point cloud for m = 4..13
    ray_rows = []
    dirs = {
        "H_perp_xi0": xi_perp,
        "off_1": np.array([1, 0, 0], dtype=np.int64),
        "off_alpha": np.array([0, 1, 0], dtype=np.int64),
        "off_alpha2": np.array([0, 0, 1], dtype=np.int64),
    }
    for m in [4, 6, 8, 10, 12, 13]:
        mod = 3 ** m
        atoms_t = iterate_exact_ifs_1d(lambda y, md: p1_branches(y, md, m), m, mod, seed=1)
        # Genuine 3D point cloud Z = (t, t^2, 0) in O_K / 3^m O_K
        Z = np.stack([atoms_t % mod, (atoms_t * atoms_t) % mod, np.zeros_like(atoms_t)], axis=1)
        row = {"m": m, "norm_xi_K": f"27^{m}"}
        for name, c_vec in dirs.items():
            # Compute actual 3D trace inner product c^T * G * Z_i mod 3^m (NO shortcut!)
            dual_vec = (G @ c_vec) % mod
            # Compute in Python/int64 safely using mod reductions
            tr_vals = (
                (int(dual_vec[0]) * Z[:, 0])
                + (int(dual_vec[1]) * Z[:, 1])
                + (int(dual_vec[2]) * Z[:, 2])
            ) % mod
            angles = (-2.0 * math.pi / float(mod)) * tr_vals.astype(np.float64)
            val = abs(np.mean(np.exp(1j * angles)))
            row[name] = round(float(val), 6)
        ray_rows.append(row)

    return {"N2_full_3D_shell": full_3d_rows, "N2_rays": ray_rows}


def main():
    t0 = time.time()
    res_p1_n1 = run_p1_and_n1()
    res_p2 = run_p2()
    res_p3 = run_p3()
    res_n2 = run_n2()
    elapsed = round(time.time() - t0, 2)

    # Assertions verifying non-tautological dual-litmus separation
    assert res_p1_n1["P1_rows"][-1]["sup_fourier"] < 0.06, "P1 must show strong Fourier decay"
    assert res_p1_n1["N1_rows"][-1]["sup_fourier"] > 0.45, "N1 linear control must NOT decay"
    assert res_p1_n1["P1_digits"][-1]["tv_to_uniform"] < 0.01, "P1 base-3 digits must approach uniform"
    assert res_p1_n1["P1_block2"][-1]["tv_block2_to_uniform"] < 0.02, "P1 2-digit blocks must approach uniform"
    assert res_p1_n1["N1_digits"][-1]["freqs"][0] == 0.0, "N1 linear Cantor must omit digit 0"
    assert res_p2["P2_odd_shell_rows"][-1]["sup_fourier"] < 0.20, "P2 wild-ramification odd shells must show strong decay"
    assert all(r["sup_even_shell"] < 1e-12 for r in res_p2["P2_even_shell_exact_zero_check"]), "P2 even shells cancel identically"
    assert res_p2["P2_block2"][-1]["tv_block2_to_uniform"] < 0.05, "P2 2-digit blocks must approach uniform"
    assert res_p3["P3_full_2D_shell"][-1]["sup_fourier_full_2D"] < 0.45, "P3 Mobius circle must show 2D decay"
    assert max(res_p3["P3_rays"][-1][k] for k in res_p3["P3_rays"][-1] if k.startswith("ray_")) < 0.03, "P3 rays must decay"
    assert abs(res_n2["N2_rays"][-1]["H_perp_xi0"] - 1.0) < 1e-12, "N2 must equal 1 on H^perp"
    assert res_n2["N2_rays"][-1]["off_1"] < 0.02, "N2 must decay off H^perp"
    assert res_n2["N2_rays"][-1]["off_alpha"] < 0.02, "N2 must decay along alpha off H^perp"

    report = {
        "elapsed_seconds": elapsed,
        "status": "ALL_DUAL_LITMUS_CHECKS_PASSED",
        "P1_and_N1": res_p1_n1,
        "P2_wild_ramification_Q2": res_p2,
        "P3_Mobius_circle_Q3sqrt2": res_p3,
        "N2_degree3_curved_hyperplane_trap": res_n2,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
