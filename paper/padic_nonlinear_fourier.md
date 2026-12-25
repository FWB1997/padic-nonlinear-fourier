# Power-Law Fourier Decay, Subfield-Curve Rigidity, and Base-$p$ Normality for Nonlinear Expanding Analytic and Rational Maps over Local Fields

**Author:** FWB1997  
**Authorship & AI-Assistance Disclosure:** The mathematical formulation, proof construction, Lean 4.36.0 formalization, and deterministic numerical verification scripts in this project were primarily completed by **Gemini 4 Neon** under human research direction and oversight.  
**Date:** December 22, 2026

*(Synchronized Markdown companion to the formal AMS-art manuscript `paper/main.tex`.)*

---

## Abstract

We establish a sharp characterization of power-law Fourier decay for Hölder Gibbs measures of nonlinear expanding $K$-analytic Markov iterated function systems (IFS) and hyperbolic rational maps over arbitrary finite extensions $K/\mathbb{Q}_p$ of degree $d = [K:\mathbb{Q}_p]$. Unlike the real and complex settings---where Dolgopyat's method relies on uniform non-integrability (UNI) of the real-valued log-derivative potential---nonlinear expanding maps over local fields frequently have locally constant $|\phi_a'|_K$, causing real temporal-distance variation to vanish identically while the $K$-valued nonlinearity $N(\phi_a) = \phi_a''/\phi_a'$ remains non-degenerate.

Developing a purely non-Archimedean engine combining twisted nonlinearity coboundary rigidity, exact zero-remainder ultrametric linearization, $q^{-r/2}$-subdivided quadratic-curving absorption, and an asymmetric $L^2$-flattening multilinear exponential-sum estimate over $\mathcal{O}_K/\varpi^m\mathcal{O}_K$, we prove that for any mixing $K$-analytic expanding Markov IFS satisfying the Strong Separation Condition (SSC) and not locally $C^{\mathrm{an}}$-conjugate to an affine IFS, the following are equivalent for every Hölder Gibbs measure $\mu$:

1. **Power-law $K$-Fourier decay:** $\exists C, \delta > 0$ such that $|\widehat{\mu}(\xi)| \le C |\xi|_K^{-\delta}$ for all $\xi \in K \setminus \{0\}$;
2. **Rajchman property:** $\lim_{|\xi|_K \to \infty} \widehat{\mu}(\xi) = 0$;
3. **Local $\mathbb{Q}_p$-hyperplane non-degeneracy:** No nonempty open subset of the attractor $J$ lies in a proper affine $\mathbb{Q}_p$-hyperplane $x_0 + H \subsetneq K$.

In extensions of degree $[K:\mathbb{Q}_p] \ge 3$, curved proper-subfield embeddings $\gamma(\mathbb{Q}_p) \subset x_0 + H$ produce a new obstruction absent over $\mathbb{C}/\mathbb{R}$, whereas $\mathbb{Q}_p$-linearly non-degenerate Möbius circles retain full $K$-Fourier decay. For hyperbolic rational maps $f \in K(z)$ ($D = \deg f \ge 2$) with compact infinite Cantor Julia set $J_f \subset K$, a short Poincaré commutator-translation rigidity proof rules out local $C^{\mathrm{an}}$-affine conjugacy unconditionally (including wildly ramified maps $p \mid D$). Hence every Hölder Gibbs measure (in particular the Brolin--Lyubich measure) enjoys unconditional power-law Fourier decay over $\mathbb{Q}_p$ and satisfies the exact $\mathbb{Q}_p$-hyperplane dichotomy over arbitrary $K/\mathbb{Q}_p$. As applications, we prove an exact $O(n^d)$ ultrametric Davenport--Erdős--LeVeque Fourier-$\ell^1$ criterion yielding $\mu$-a.e. base-$p$ normality, together with local-field Tomas--Stein $L^2(\mu)$ Fourier restriction, ultrametric Taibleson--Lipschitz regularity $\Lambda_{m\delta - 1}(K)$ of self-convolutions, and Steinhaus interiors. Four core algebraic and finite-harmonic-analysis engines---plus an end-to-end measure-theoretic proof of Theorem 1.6(a) on $\mathbb{Z}_p$---are machine-verified in Lean 4.36.0 (`66 audited theorems`, `0 sorry`, standard axioms only), and all positive and negative regimes are illustrated in Appendix A by exact Hensel-lifted FFT computations.

---

## 1. Setup and Main Theorems

Let $K/\mathbb{Q}_p$ be a finite extension of degree $d = e f$, with ring of integers $\mathcal{O}_K$, uniformizer $\varpi = \varpi_K$, residue field $\mathbb{F}_q$ ($q = p^f$), normalized absolute value $|\varpi|_K = q^{-1}$, Haar measure $m_K(\mathcal{O}_K) = 1$, and different ideal $\mathfrak{D}_{K/\mathbb{Q}_p} = \varpi_K^{d_K}\mathcal{O}_K$. Define the normalized additive character of exact conductor $\mathcal{O}_K$:

$$\widetilde{\psi}_K(z) := \psi_p\bigl(\operatorname{Tr}_{K/\mathbb{Q}_p}(\varpi_K^{-d_K} z)\bigr), \qquad \widehat{\mu}(\xi) := \int_K \widetilde{\psi}_K(\xi x)\,d\mu(x).$$

### Theorem 1.2 (Power-Law Fourier Decay Engine over $K/\mathbb{Q}_p$, `thm:main`)
Let $\Phi = \{\phi_a\}_{a \in \mathcal{A}}$ be a mixing finite $K$-analytic expanding Markov IFS satisfying the **Strong Separation Condition (SSC)** on $K$ with Cantor attractor $J \subset K$ and Hölder Gibbs probability measure $\mu$. Assume:
- **(i) Non-Affinity:** $\Phi$ is not locally $C^{\mathrm{an}}$-conjugate to a locally affine IFS;
- **(ii) Subfield-Curve Non-Degeneracy:** For every proper subfield $\mathbb{Q}_p \subseteq F \subsetneq K$, no nonempty open subset of $J$ is contained in an $F$-analytic curve $\gamma(U) \subset K$ (vacuous when $K = \mathbb{Q}_p$).

Then there exist $C, \delta > 0$ such that $|\widehat{\mu}(\xi)| \le C |\xi|_K^{-\delta}$ for all $\xi \in K \setminus \{0\}$.

### Theorem 1.3 (Sharp Hyperplane Dichotomy over Arbitrary $K/\mathbb{Q}_p$, `thm:dichotomy`)
Let $K/\mathbb{Q}_p$ be any finite extension and $\Phi$ a mixing finite $K$-analytic expanding Markov IFS (satisfying SSC) not locally $C^{\mathrm{an}}$-conjugate to an affine IFS over $K$, with Cantor attractor $J \subset K$ and Hölder Gibbs measure $\mu$. The following are equivalent:
1. Power-law $K$-Fourier decay: $\exists C, \delta > 0$ with $|\widehat{\mu}(\xi)| \le C |\xi|_K^{-\delta}$ ($\forall \xi \in K \setminus \{0\}$);
2. Rajchman property: $\lim_{|\xi|_K \to \infty} \widehat{\mu}(\xi) = 0$;
3. Local $\mathbb{Q}_p$-hyperplane non-degeneracy: no nonempty open subset of $J$ is contained in a proper affine $\mathbb{Q}_p$-hyperplane $x_0 + H \subsetneq K$.

### Theorem 1.4 (Hyperbolic Rational Maps over $K/\mathbb{Q}_p$, `thm:rational`)
Let $f \in K(z)$ ($\deg f \ge 2$) be hyperbolic on its compact infinite Cantor Julia set $J_f = J_{\mathrm{Berk}}(f) \subset K$, and let $\mu$ be any Hölder Gibbs measure on $J_f$ (in particular the Brolin--Lyubich measure).
- **(a) Intrinsic non-affinity:** The inverse-branch Markov IFS $\Phi_f$ is never locally $C^{\mathrm{an}}$-conjugate to an affine IFS over $K$ (including wild ramification $p \mid \deg f$).
- **(b) Unconditional decay over $\mathbb{Q}_p$:** If $K = \mathbb{Q}_p$, then $|\widehat{\mu}(\xi)| \le C |\xi|_p^{-\delta}$ for all $\xi \in \mathbb{Q}_p \setminus \{0\}$, hence $\dim_{\mathrm{F}}(J_f) \ge 2\delta > 0$.
- **(c) Sharp dichotomy over $K/\mathbb{Q}_p$:** For arbitrary $K/\mathbb{Q}_p$, $\mu$ satisfies the full equivalence (1) $\iff$ (2) $\iff$ (3) of Theorem 1.3. In particular, for any degree-$d$ extension $K = \mathbb{Q}_p(\alpha)$ ($d \ge 2$) and hyperbolic $f_0 \in \mathbb{Q}_p(z)$, the Möbius conjugate $f = M \circ f_0 \circ M^{-1}$ with $M(z) = 1/(z-\alpha)$ has $\mathbb{Q}_p$-linearly non-degenerate circle $M(\mathbb{Q}_p)$ and retains full power-law $K$-Fourier decay.

### Theorem 1.6 (Exact $O(n^d)$ Ultrametric DEL Criterion and Base-$p$ Normality, `thm:normality`)
Let $\mu$ be any Borel probability measure on $\mathcal{O}_K$ with $|\widehat{\mu}(\xi)| \le C |\xi|_K^{-\delta}$ ($\xi \neq 0$).
- **(a)** For $K = \mathbb{Q}_p$, $\mu$-a.e. $x \in \mathbb{Z}_p$ is base-$p$ normal under $T_p(x) = (x - d_0(x))/p$.
- **(b)** For arbitrary $K/\mathbb{Q}_p$, $\mu$-a.e. $x \in \mathcal{O}_K$ is jointly base-$p$ normal under the coordinatewise base-$p$ shift $T_p^{\mathrm{vec}}$; if $K/\mathbb{Q}_p$ is unramified or $\varpi_K^e = \pm p$ with $\mathbb{F}_p$-box digits, $\mu$-a.e. $x \in \mathcal{O}_K$ is base-$\varpi$ normal under $T_\varpi$. *(Non-box / Teichmüller digits break the 1D geometric-sum factorization and can incur exponential $\ell^1$ growth.)*

### Corollary 1.7 (Local-Field Tomas--Stein Restriction, Self-Convolutions, and Steinhaus Interior, `cor:restriction`)
Let $\mu$ be compactly supported on $K$ with Frostman bound $\mu(B(x,r)) \le C_s r^s$ and Fourier decay $|\widehat{\mu}(\xi)| \le C_\delta |\xi|_K^{-\delta}$ ($s, \delta \in (0, 1]$).
- **(a) (cf. Mockenhaupt 2000, Papadimitropoulos 2010, Bak--Seeger 2011, R. Fraser--Hambrook 2020):** With $p_0 = \frac{2(1 - s + \delta)}{2(1 - s) + \delta}$ ($p_0' = 2 + \frac{2(1-s)}{\delta}$), $\|\widehat{g}\|_{L^2(\mu)} \le C_r \|g\|_{L^r(K, m_K)}$ holds for all $1 \le r \le p_0$ (including the endpoint via Bak--Seeger Lorentz interpolation).
- **(b)** For every integer $m > 1/\delta$, $\mu^{*m} = h_m\,dm_K$ with $h_m \in C_0(K)$ in the ultrametric Taibleson--Lipschitz space $\Lambda_{m\delta - 1}(K)$ (Lipschitz for $m \ge 2/\delta$), and the $m$-fold sumset $J + \cdots + J$ contains a nonempty clopen ball.

---

## 2. Architecture of the Proofs

Full line-by-line proofs appear in `paper/main.tex` (Sections 2 through 6). The key innovations are:

1. **Exact $N=1$ Local Similitude, Twisted Coboundary, and Montel Separation (Section 2):**
   - On balls where $\sup_{k \ge 2} |a_k|_K r^{k-1} \le \theta |a_1|_K$ ($\theta < 1$), $|g(x) - g(y)|_K = |a_1|_K |x - y|_K$ identically, and $|\xi|_K |g(x) - a_0 - a_1(x-x_0)|_K \le 1$ gives exact zero-remainder linearization $\widetilde{\psi}_K(\xi g(x)) = \widetilde{\psi}_K(\xi a_0)\widetilde{\psi}_K(\xi a_1(x-x_0))$.
   - Local $C^{\mathrm{an}}$-affine conjugacy is equivalent to solvability of $\tau(x) = N(\phi_a)(x) + \tau(\phi_a(x))\phi_a'(x)$ ($N(\phi) = \phi''/\phi'$). When unsolvable, $K$-adic Montel compactness of uniformly bounded Tate series $\{N(\phi_{\mathbf{w}})\}$ produces arbitrary-ratio separation $|N(\phi_{\tilde{\mathbf{w}}_1})(y) - N(\phi_{\tilde{\mathbf{w}}_2})(y)|_K > C_0 \max(|\phi_{\tilde{\mathbf{w}}_1}'(y)|_K, |\phi_{\tilde{\mathbf{w}}_2}'(y)|_K)$ on a cylinder $B_0$.

2. **Asymmetric $L^2$-Flattening Multilinear Engine over $R_m = \mathcal{O}_K/\varpi^m\mathcal{O}_K$ (Section 3):**
   - **Self-contained bounded generation (Lemma 3.3):** Directly deduced in 5 explicit steps from de Saxcé (2025, Theorem 4) via two exact constant-1 ultrametric fiber inequalities, compact finite-net uniformity, geometric-ladder scale pigeonholing, and a 6-line finite-ring Fourier transition showing $|S| > q^{(1-\varepsilon_1/4)m} \implies \varpi^{\lceil \varepsilon_1 m\rceil} R_m \subseteq S^2 - S^2 + S^2 - S^2$. Crucially, $A + AA$ only obstructs on proper subfields $F \subsetneq K$ themselves (Remark 3.4), so affine translates $c + u\mathcal{O}_F$ ($c \notin F$ or $u \notin F$) do not obstruct Lemma 3.3.
   - **Asymmetric $L^2$-flattening (Lemma 3.5):** Defining $\mathcal{T}_\sigma(\mu) := (\sigma \boxtimes \mu) \boxplus \widetilde{(\sigma \boxtimes \mu)}$ with $\mu$ on all of $R_m$ and $\sigma$ on $R_m^\times$ eliminates the $q = 2$ non-unit trap completely. Extracting relative multipliers $u_*^{-1} u$ via Schoen asymmetric BSG + Ruzsa covering, restricting to a dyadic level set $U_3$ of $\sigma$, and applying Lemma 3.3 to $B = (u_*^{-1} U_3) \cup \{0, 1\}$ together with the different-summands Plünnecke--Ruzsa inequality (Tao--Vu 2006, Corollary 6.29) and a dual-scale additive-energy count over $Z = \varpi^{\lceil m/16 \rceil} R_m$ proves $\|\mathcal{T}_\sigma(\mu)\|_2 \le q^{-\delta_2 m}\|\mu\|_2$ whenever $\|\mu\|_2^2 \ge q^{-3m/4}$.
   - **Constant-1 Cauchy--Schwarz bridge (Proposition 3.6):** Iterating an exact constant-1 two-sided asymmetric Cauchy--Schwarz reduction followed by terminal Plancherel yields $|S|^{2^{2r+1}} \le q^m \|\mu_r\|_2^2 \|\nu_r\|_2^2 \le q^{-m/2}$.

3. **Merged-Block Linearization, $q^{-r/2}$-Subdivision, and Minimal-Subfield Descent (Section 4):**
   - Fixing $\kappa_0 := \frac{1}{8}\min(\kappa_1, s, \min_{\mathbb{Q}_p \subseteq F \subsetneq K} \kappa_F) > 0$ strictly before invoking Theorem 3.1 gives $(k, \varepsilon_0, \delta_0)$ without circularity. Under edge-path indexing, independent intrinsic block stopping times with $m := \lfloor (N - C_*)/(2k + 2) \rfloor$ ($N - C_* = (2k+2)m + r_N$, $0 \le r_N \le 2k+1$ absorbed into $C_\Phi', C_\Phi''$), $L_{\mathrm{odd}} = m + C_\Phi''$, $L_{\mathrm{even}} = m + C_3$, $s_{\mathrm{in}} = m + C_\Phi'$ decouple even blocks with $O(k \theta_g^{c_2 m})$ Gibbs error and give effective modulus $(1 - \gamma)m - 2kc_1 \le m_{\mathrm{eff}} \le m + 2k + 1$; linearizing strictly in the innermost variable $z \in B(z_0, q^{-s_{\mathrm{in}}})$ with merged derivatives $X_j(\mathbf{w}_{2j}) = (\phi_{\mathbf{w}_{2j-1}} \circ \phi_{\mathbf{w}_{2j}})'(z_{2j}^*)$ makes both Taylor remainders and cross-block couplings vanish identically inside $\widetilde{\psi}_K$.
   - Splitting $\mathbf{w}_{2j} = \mathbf{a}\mathbf{b}$ with $L_{\mathbf{b}} = \lfloor m/2 \rfloor + C_3$ and $L_{\mathbf{a}} = \lceil m/2 \rceil \ge \lfloor m/2 \rfloor$, pairing $(\mathbf{a}, \mathbf{a}')$ via Cauchy--Schwarz over $\mathbf{b}$ for the restricted sub-probability measure $\sigma_{j, v_j}$ cancels both $\phi_{\mathbf{b}}'$ and the coset unit $u$ in the exact ratio $\widetilde{R}_{\mathbf{a},\mathbf{a}'}(y) = X_j(\mathbf{a}\mathbf{b})/X_j(\mathbf{a}'\mathbf{b})$. For each fixed $r \in [\varepsilon_0 m_{\mathrm{eff}}, \lfloor m_{\mathrm{eff}}/4 \rfloor]$ at the $r$-dependent scale $s_0 := \lfloor r/4 \rfloor$, partitioning $J$ into balls $B_\alpha = B(y_\alpha, c q^{-s_0})$ combines the quasi-Bernoulli relative Frostman bound on $B_\alpha$ (hypothesis (i)) with subdividing $B_\alpha$ into sub-balls of radius $\rho_\beta = \min(c q^{-s_0}, M_2^{-1/2} q^{-r/2})$ to absorb quadratic curving errors identically into $\mathcal{N}_{\varpi^r}(\mathcal{O}_F)$ (hypothesis (ii)), reducing to uniform conditional affine $F$-line non-concentration of $\mu$ (proved via Montel precompactness + multi-scale Gibbs induction).
   - For Theorem 1.3, a 5-line Vandermonde polarization proof shows that for any $F$-analytic curve $\gamma : U \subset F \to K$, local $\mathbb{Q}_p$-hyperplane containment is equivalent to local $F$-hyperplane containment. Descending to the minimal subfield $F \subseteq K$ via a finite Markov family of $F$-analytic immersions $\gamma_b$ (avoiding isolated critical points) automatically inherits non-affinity from $\Phi$ over $K$ to $\widetilde{\Phi}$ over $F$; uniform Weierstrass sublevel estimates on $S_K = \bigcup_{r=0}^{e_{K/F}-1} \varpi_K^{-r}\mathcal{O}_K^\times$ and prepending $\widetilde{\phi}_{\mathbf{w}_0}$ into the Theorem 1.2 multilinear engine over $F$ with **per-cylinder** active modulus $m'(\mathbf{w}_0) = \lfloor (N'(\mathbf{w}_0) - C_*')/(2k+2) \rfloor$ (conditioning on $(\mathbf{w}_0, \mathbf{w}_1, \mathbf{w}_3, \dots, \mathbf{w}_{2k+1})$ so $\mathbf{w}_1$ buffers $\mathbf{w}_2$ from $\mathbf{w}_0$ while preserving $\nu(I_{\mathbf{w}_0})$, and using $\|N(\widetilde{\phi}_{\mathbf{w}_0})\| \le M_0$) complete the proof.

4. **Poincaré Commutator-Translation Rigidity (Section 5):**
   - A local $C^{\mathrm{an}}$-affine conjugacy of a hyperbolic rational map $f \in K(z)$ yields a global $\mathbb{C}_p$-meromorphic Poincaré map $\widetilde{\Psi} : \mathbb{C}_p \to \mathbb{P}^1(\mathbb{C}_p)$ satisfying $\widetilde{\Psi}(\lambda w) = g(\widetilde{\Psi}(w))$ ($|\lambda|_K > 1$) and an affine symmetry $\beta(w) = \tilde{\zeta} w + c$ ($c \neq 0$). Conjugating by $\lambda$ gives $\beta_1(w) = \tilde{\zeta} w + \lambda c$, whose commutator $\tau = \beta_1 \circ \beta^{-1}(w) = w + (\lambda - 1)c$ is a nonzero pure translation $T = (\lambda - 1)c \neq 0$ preserving $\widetilde{\Psi}$. Writing $\widetilde{\Psi} = F/G$ in lowest terms in the PID $\mathbb{C}_p\langle w/T \rangle$, the nonzero Tate series $F - aG$ vanishes at the infinitely many distinct points $\{n T : n \in \mathbb{N}\}$ inside the closed ultrametric disk $\{|w|_p \le |T|_p\}$, contradicting Weierstrass preparation.

---

## 3. Lean 4.36.0 Core & End-to-End Theorem 1.6(a) Formalization (Table 1)

All five Lean 4 modules compile under `leanprover/lean4:v4.36.0` and `mathlib4` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with `autoImplicit = false`, `relaxedAutoImplicit = false`, `0 sorry`, `0 admit`, `0 native_decide`, and zero custom axioms (`#print axioms` on all **66 exported theorems** in `lean/PadicNonlinearFourier.lean` shows exclusively subsets of `[propext, Classical.choice, Quot.sound]`). In particular, `PadicNormalityAE.lean` delivers a complete end-to-end machine-verified proof of **Theorem 1.6(a)** on Borel probability measures over $\mathbb{Z}_p$, while `TwistedCoboundary.lean` verifies the formal power-series identities and algebraic commutator-translation core (radius-of-convergence bounds and analytic/dynamical assembly are verified in the manuscript proofs).

| Component | Manuscript Role | Verification Status |
| --- | --- | --- |
| `TwistedCoboundary.lean` (12 audited theorems) | Formal nonlinearity cocycle (2.3), affine $\iff N = 0$, Lemma 2.2 formal power-series equivalence (for given series $h$ and fixed-point $\phi$), and Theorem 5.1 algebraic commutator-translation core | **Machine-verified in Lean 4.36.0** (using `PowerSeries.derivative_subst`, `IsUltrametricDist`) |
| `UltrametricLinearization.lean` (13 audited theorems) | Lemma 2.1(a)-(c): exact $N = 1$ local similitude (general & power series), zero-remainder character linearization, and quadratic-curving affine-line pullback step (used in Proposition 4.2(b)) | **Machine-verified in Lean 4.36.0** over arbitrary ultrametric normed fields |
| `FiniteRingHarmonicBridge.lean` (20 audited theorems) | Proposition 3.6: finite-ring DFT (bridged to `ZMod.dft`), Parseval, Young $\ell^2$ contraction, exact constant-1 asymmetric Cauchy--Schwarz reduction, terminal Plancherel, and conditional flattening-to-decay reduction (taking `hμ_flat`, `hν_flat` as hypotheses; strict power decay for $\alpha \in (0, 1/2)$) | **Machine-verified in Lean 4.36.0** over arbitrary finite commutative rings |
| `UltrametricDEL.lean` (6 audited theorems) | Lemma 6.1 exact shifted-cylinder factorization, spectral gap, explicit $3 + n\log p$ $\ell^1$ bound, ultrametric non-cancellation, and $O(1/N)$ DEL variance bound | **Machine-verified in Lean 4.36.0** (bridged to `ZMod.dft`) |
| `PadicNormalityAE.lean` (15 audited theorems) | **End-to-end Theorem 1.6(a):** measurability of `PadicInt.toZModPow`, $p$-adic Fourier expansion, correlation decay, $O(1/N)$ $L^2$ variance, Markov + Borel--Cantelli, $\mu$-a.e. limiting frequency $p^{-L}$ for all $L \ge 1$ and $a \in \mathbb{Z}/p^L\mathbb{Z}$ | **End-to-end machine-verified in Lean 4.36.0** on `MeasureTheory.Measure ℤ_[p]` |
| Published upstream theorems | de Saxcé (2025, Thm. 4), Salehi Golsefidy (2020, Thm. 1), Tao--Vu (2006, Cor. 6.29), Petridis (2012), Schoen (2015), Bowen (1975) / Parry--Pollicott (1990), Favre--Rivera-Letelier (2010), Papadimitropoulos (2010), Bak--Seeger (2011), R. Fraser--Hambrook (2020) | **Cited peer-reviewed literature** (primary-source verified; not re-formalized in Lean) |
| Analytic & dynamical assembly | Lemma 2.3 (Montel compactness), Lemmas 3.3 & 3.5, Section 4 Gibbs decoupling & minimal-subfield descent, global rigid meromorphic extension | **Human/referee-verified paper proofs** (unformalized in Lean) |

---

## Appendix A. Deterministic Dual-Litmus Numerical Verification (Tables 2 & 3)

All numbers below are transcribed verbatim from a single deterministic run (`0.77s`) of `scripts/verify_nonlinear_padic_fourier.py`, which computes exact finite-scale measure projections $(\pi_{\varpi^m})_* \mu$ via exact Hensel-lifted inverse branches (with extra working precision $2^{m+4}$ for $p=2$, verified seed-independent across distinct initial seeds) and exact FFT / 3D trace sums. Fitted slopes $\hat{\delta}$ are finite-scale empirical slopes, not certified asymptotic lower bounds on $\delta$.

### Table 2: 1D Full-Shell FFT Comparison (P1 vs. N1 on $\mathbb{Q}_3$, and Wild-Ramification P2 on $\mathbb{Q}_2$, odd shells $2^{2j+1}$; even shells $2^{2j}$ vanish identically)

| $m$ ($\mathbb{Q}_3$) | P1 $\sup|\widehat{\mu}|$ | P1 $\hat{\delta}_{\mathrm{eff}}$ | N1 $\sup|\widehat{\mu}|$ | Common RMS | $m$ ($j$, $\mathbb{Q}_2$) | P2 $\sup|\widehat{\mu}|$ | P2 $\hat{\delta}_{\mathrm{eff}}$ | P2 RMS |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | 0.391384 | 0.21347 | 0.466318 | 0.176777 | 9 (4) | 0.487585 | 0.11514 | 0.250000 |
| 6 | 0.258350 | 0.20533 | 0.466275 | 0.088388 | 11 (5) | 0.467406 | 0.09975 | 0.176777 |
| 8 | 0.153933 | 0.21291 | 0.466275 | 0.044194 | 13 (6) | 0.341630 | 0.11919 | 0.125000 |
| 10 | 0.092035 | 0.21715 | 0.466275 | 0.022097 | 15 (7) | 0.293396 | 0.11794 | 0.088388 |
| 12 | 0.050076 | 0.22712 | 0.466275 | 0.011049 | 17 (8) | 0.234595 | 0.12304 | 0.062500 |
| 13 | 0.040007 | 0.22537 | 0.466275 | 0.007812 | 19 (9) | 0.192480 | 0.12512 | 0.044194 |
| Fit / Limit | $\hat{\delta} = 0.24568$ | --- | Exact limit 0.466275 | --- | 21 (10) | 0.145632 ($\hat{\delta} = 0.14879$) | 0.13236 | 0.031250 |

- **Base-$p$ normality diagnostics:** P1 base-3 marginal TV drops from `0.333333` ($n=0$) to `0.001628` ($n=12$) and 2-digit block TV drops from `0.555556` to `0.008247` ($n=10$); N1 remains frozen at `0.333333` (zero frequency of digit `0`) and `0.555556`. For P2 (exact even shells $m = 4, 8, 12, 16$ verified identically `0.000000`), non-tautological base-2 2-digit block TV drops from `0.500000` ($n=0$) to `0.011719` ($n=17$) and `0.000000` ($n=18$).

### Table 3: Local-Field Extensions P3 (Möbius Circle in $\mathbb{Q}_3(\sqrt{2})$) and N2 (Degree-3 Curved-Subfield Hyperplane Trap in $\mathbb{Q}_3(\alpha)$)

| $m$ | P3 $(1,0)$ | P3 $(0,1)$ | P3 $(1,1)$ | P3 $(1,2)$ | N2 $H^\perp$ ($\xi_0$) | N2 off-$H^\perp$ ($1$) | N2 off-$H^\perp$ ($\alpha$) | N2 off-$H^\perp$ ($\alpha^2$) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | 0.081763 | 0.391936 | 0.107213 | 0.108476 | **1.000000** | 0.322428 | 0.022271 | 0.246922 |
| 6 | 0.065120 | 0.124003 | 0.072983 | 0.087794 | **1.000000** | 0.036652 | 0.133900 | 0.099263 |
| 8 | 0.091963 | 0.021610 | 0.046691 | 0.062484 | **1.000000** | 0.012889 | 0.123309 | 0.056690 |
| 10 | 0.013959 | 0.008469 | 0.033740 | 0.025533 | **1.000000** | 0.044744 | 0.008921 | 0.025711 |
| 12 | 0.022102 | 0.011844 | 0.018016 | 0.012489 | **1.000000** | 0.013515 | 0.007539 | 0.011999 |
| 13 | 0.016213 | 0.017266 | 0.009845 | 0.012507 | **1.000000** | 0.004143 | 0.005092 | 0.005967 |

Full 2D shell FFTs for P3 on $(\mathbb{Z}/3^m\mathbb{Z})^2$ decay from `0.939693` ($m=2$) down to `0.403173` ($m=7$, $2187^2$ grid, RMS `0.082680`). Full 3D shell FFTs for N2 on $(\mathbb{Z}/3^m\mathbb{Z})^3$ ($m=2,3,4$) confirm $\min_{H^\perp} = \sup_{H^\perp} = 1.000000$ identically while $\sup_{\mathrm{dist}(\xi, H^\perp) = |\xi|_K} |\widehat{\mu_{\mathrm{N2}}}(\xi)|$ drops from `0.739881` ($m=2$) to `0.542557` ($m=4$).

---

## 4. Primary-Source Verified References

See `paper/main.tex` for the full 31-entry primary-source verified bibliography (`Algom--Rodriguez Hertz--Wang`, `Bak--Seeger 2011`, `Baker--Banaji 2025`, `Baker--Khalil--Sahlsten 2024`, `Baker--Sahlsten 2023`, `Benedetto 2019`, `Bourgain 2010`, `Bourgain--Dyatlov 2017`, `Bowen 1975`, `Davenport--Erdős--LeVeque 1963`, `de Saxcé 2025`, `Favre--Rivera-Letelier 2006/2010`, `R. Fraser--Hambrook 2020`, `Hsia 2000`, `Leclerc 2023`, `Li--Sahlsten 2020`, `Liu--Liao 2026`, `Mockenhaupt 2000`, `Papadimitropoulos 2010`, `Parry--Pollicott 1990`, `Petridis 2012`, `Rivera-Letelier 2003`, `Sahlsten--Stevens 2024`, `Salehi Golsefidy 2020`, `Schoen 2015`, `Shen 2026`, `Tao--Vu 2006`).
