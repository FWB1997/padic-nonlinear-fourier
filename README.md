# Power-Law Fourier Decay, Subfield-Curve Rigidity, and Base-$p$ Normality for Nonlinear Expanding Analytic and Rational Maps over Local Fields

> **Authorship & AI-Assistance Disclosure:** Almost all mathematical formulation, proof construction, Lean 4.36.0 formalization, and deterministic numerical verification in this repository were completed by **Gemini 4 Neon** under the research direction and oversight of `FWB1997`.

## Overview

This repository accompanies the paper *"Power-Law Fourier Decay, Subfield-Curve Rigidity, and Base-$p$ Normality for Nonlinear Expanding Analytic and Rational Maps over Local Fields"* (`paper/main.tex`, with a synchronized Markdown overview in `paper/padic_nonlinear_fourier.md`).

### Main Results

Let $K/\mathbb{Q}_p$ be a finite extension of degree $d = [K:\mathbb{Q}_p]$, ring of integers $\mathcal{O}_K$, uniformizer $\varpi$, residue field $\mathbb{F}_q$, and normalized additive character $\widetilde{\psi}_K(z) = \psi_p(\operatorname{Tr}_{K/\mathbb{Q}_p}(\varpi^{-d_K} z))$ of exact conductor $\mathcal{O}_K$.

1. **Theorems 1.2 & 1.3 (Sharp Hyperplane Dichotomy for Nonlinear $K$-Analytic IFS):** For any mixing finite $K$-analytic expanding Markov IFS satisfying the Strong Separation Condition (SSC) and not locally $C^{\mathrm{an}}$-conjugate to an affine IFS over $K$, and any Hölder Gibbs probability measure $\mu$ on its Cantor attractor $J \subset K$, the following are equivalent:
   - Power-law $K$-Fourier decay $|\widehat{\mu}(\xi)| \le C |\xi|_K^{-\delta}$ ($\xi \in K \setminus \{0\}$);
   - The Rajchman property $\lim_{|\xi|_K \to \infty} \widehat{\mu}(\xi) = 0$;
   - No nonempty open subset of $J$ lies in a proper affine $\mathbb{Q}_p$-hyperplane $x_0 + H \subsetneq K$.
2. **Theorem 1.4 (Hyperbolic Rational Maps over $K/\mathbb{Q}_p$):** Every hyperbolic rational map $f \in K(z)$ ($\deg f \ge 2$) with compact infinite Cantor Julia set $J_f \subset K$ is intrinsically non-affine-conjugate (including wildly ramified cases $p \mid \deg f$), proved via a 6-line Poincaré commutator-translation rigidity theorem. Consequently, every Hölder Gibbs measure (including the Brolin--Lyubich measure) has unconditional power-law Fourier decay over $\mathbb{Q}_p$, and satisfies the exact $\mathbb{Q}_p$-hyperplane dichotomy over arbitrary $K/\mathbb{Q}_p$ (recovering decay on $\mathbb{Q}_p$-linearly non-degenerate Möbius circles $M(\mathbb{Q}_p)$ while explaining the degree-$\ge 3$ curved-subfield hyperplane obstruction $\gamma(t) = t + \alpha t^2 \in H \subsetneq \mathbb{Q}_p(\alpha)$).
3. **Theorem 1.6 (Base-$p$ / Base-$\varpi$ Normality — Part (a) End-to-End Machine-Verified in Lean 4):** Exact $O(n^d)$ ultrametric Davenport--Erdős--LeVeque Fourier-$\ell^1$ engine proving $\mu$-a.e. base-$p$ normality on $\mathbb{Z}_p$ (formally verified end-to-end on `MeasureTheory.Measure ℤ_[p]` in `PadicNormalityAE.lean`) and joint base-$p$ / $\mathbb{F}_p$-box base-$\varpi$ normality on $\mathcal{O}_K$ (with explicit counterexample note for non-box Teichmüller digits).
4. **Corollary 1.7 (Local-Field Harmonic Analysis):** Combining power-law Fourier decay with the local-field Mockenhaupt--Papadimitropoulos--Bak--Seeger--Fraser--Hambrook restriction framework gives $L^2(\mu)$ restriction for $1 \le r \le p_0 = \frac{2(1 - s + \delta)}{2(1 - s) + \delta}$, ultrametric Taibleson--Lipschitz $\Lambda_{m\delta - 1}(K)$ / Lipschitz self-convolution densities for $m > 1/\delta$, and nonempty clopen interior of $J + \cdots + J$.

## Repository Structure

```text
padic-nonlinear-fourier/
├── paper/
│   ├── main.tex                         # Complete AMS-art manuscript (Theorems 1.2-1.6, Corollary 1.7, Appendix A, 31 verified references)
│   └── padic_nonlinear_fourier.md       # Synchronized Markdown companion
├── lean/
│   ├── lean-toolchain                   # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                    # Portable mathlib4 rev fc4f59e5..., autoImplicit=false
│   ├── lake-manifest.json
│   ├── PadicNonlinearFourier.lean       # Root export + #print axioms on all 66 exported theorems
│   └── PadicNonlinearFourier/
│       ├── TwistedCoboundary.lean       # Nonlinearity cocycle, affine conjugacy iff coboundary, Poincaré commutator-translation core
│       ├── UltrametricLinearization.lean # Exact N=1 local similitude, zero-remainder character linearization, quadratic-curving absorption
│       ├── FiniteRingHarmonicBridge.lean # Finite-ring DFT (bridged to ZMod.dft), Parseval, constant-1 asymmetric CS, Plancherel
│       ├── UltrametricDEL.lean          # Shifted-cylinder DFT factorization, spectral gap, 3 + n*log(p) l^1 bound, O(1/N) variance
│       └── PadicNormalityAE.lean        # End-to-end Theorem 1.6(a) on MeasureTheory.Measure ℤ_[p] (Borel-Cantelli base-p normality)
├── scripts/
│   ├── verify_nonlinear_padic_fourier.py # Exact Hensel-lifted FFT dual-litmus controls (P1, P2, P3, N1, N2)
│   └── verify_lean_audit.py             # Automated Lean static/live axiom, LaTeX, Markdown, and privacy audit
├── .github/workflows/ci.yml             # GitHub Actions CI (Python + Lean 4.36.0)
├── LICENSE                              # MIT License
└── README.md
```

## Honest Verification Boundary

This project deliberately separates machine-verified Lean 4.36.0 kernels from cited published theorems and human-verified analytical assembly. No theorem is claimed as machine-verified unless it appears in `lean/PadicNonlinearFourier.lean` and passes `#print axioms` with exclusively standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Layer | Scope | Status |
| --- | --- | --- |
| **Lean 4.36.0 Core & End-to-End Theorem 1.6(a) (`lean/`)** | 5 modules, **66 `#print axioms`-audited theorems**: end-to-end measure-theoretic proof of **Theorem 1.6(a)** on `MeasureTheory.Measure ℤ_[p]` (`PadicNormalityAE.lean`, proving $\mu$-a.e. limiting frequency $p^{-L}$ for every block length $L \ge 1$ and $a \in \mathbb{Z}/p^L\mathbb{Z}$), plus formal power-series nonlinearity cocycle & local affine conjugacy equivalence (for given formal series $h$ and fixed-point $\phi$), Poincaré commutator-translation ultrametric infinite-orbit core, exact $N=1$ ultrametric local similitude & zero-remainder character linearization, quadratic-curving affine-line pullback step (used in Prop. 4.2(b)), finite-ring DFT (bridged to `ZMod.dft`), Parseval, Young $\ell^2$ contraction, exact constant-1 two-sided asymmetric Cauchy--Schwarz bridge, terminal Plancherel & conditional flattening-to-decay reduction (taking $L^2$-flattening bounds `hμ_flat`, `hν_flat` as hypotheses; strict power decay for $\alpha \in (0, 1/2)$), shifted-cylinder DFT factorization, spectral gap, explicit $3 + n\log p$ $\ell^1$ bound, ultrametric non-cancellation, and $O(1/N)$ DEL variance | **100% kernel-verified** (`0 sorry`, `0 admit`, `0 custom axioms`, `0 native_decide`) |
| **Upstream Published Literature** | de Saxcé (2025, Thm. 4), Salehi Golsefidy (2020, Thm. 1), Tao--Vu (2006, Cor. 6.29), Petridis (2012), Schoen (2015), Bowen (1975) / Parry--Pollicott (1990), Favre--Rivera-Letelier (2010), Papadimitropoulos (2010), Bak--Seeger (2011), R. Fraser--Hambrook (2020) | **Cited primary-source verified papers** (not re-formalized in Lean) |
| **Analytic & Dynamical Assembly (`paper/main.tex`)** | $K$-adic Montel compactness separation (Lemma 2.3), self-contained bounded generation & asymmetric $L^2$-flattening (Lemmas 3.3 & 3.5), Gibbs decoupling & minimal-subfield descent (Section 4), global rigid meromorphic extension (Theorem 5.1) | **Paper proofs** (human/referee-verified; not formalized in Lean) |

## Reproducing All Verifications

### 1. Deterministic Dual-Litmus Numerical Controls (approx. 1 second)
```bash
pip install numpy
python scripts/verify_nonlinear_padic_fourier.py
```
Computes exact finite-scale projections modulo $\varpi^m$ via exact Hensel-lifted inverse branches (with extra working precision $2^{m+4}$ for $p=2$, verified seed-independent across distinct initial seeds) and exact FFT / 3D trace sums for:
- **P1:** $f_1(x) = (x^2 - 1)/3$ on $\mathbb{Q}_3$ (constant $|f_1'|_3 = 3$; full-shell decay to `0.040007` at $3^{13}$, fit $\hat{\delta} = 0.24568$, base-3 digit TV `0.001628`).
- **N1:** Linear Cantor IFS $\psi_\pm(y) = 3y + \{1,2\}$ on $\mathbb{Q}_3$ (frozen at `0.466275`, digit `0` frequency `0.000000`).
- **P2:** Wildly ramified $f_2(x) = (x^2 - 1)/8$ on $\mathbb{Q}_2$ ($p = 2 \mid D = 2$; odd-shell decay to `0.145632` at $2^{21}$, fit $\hat{\delta} = 0.14879$, exact `0.000000` cancellation on even shells $2^4, 2^8, 2^{12}, 2^{16}$, non-tautological 2-bit block TV `0.011719` at $n=17$ and `0.000000` at $n=18$).
- **P3:** Möbius circle $M(t) = 1/(t-\sqrt{2})$ in $\mathbb{Q}_3(\sqrt{2})$ (full 2D shell decay + 4-ray decay to `0.0098-0.0173` at $9^{13}$).
- **N2:** Curved-subfield hyperplane trap $\gamma(t) = t + \alpha t^2 \in H \subsetneq \mathbb{Q}_3(\alpha)$ (exact `1.000000` on $H^\perp$ vs. decay to `0.0041-0.0060` off $H^\perp$ on the exact same computed 3D point cloud).

### 2. Automated Lean 4.36.0 Build, Axiom Audit & Cross-File Consistency
```bash
# Static Lean scan, LaTeX label/ref/cite closure, Markdown hygiene, and privacy audit:
python scripts/verify_lean_audit.py --static-only

# Full Lean 4.36.0 build + live #print axioms verification (requires elan / Lean 4.36.0):
cd lean && lake exe cache get && cd ..
python scripts/verify_lean_audit.py
```

## License

MIT License (see `LICENSE`).
