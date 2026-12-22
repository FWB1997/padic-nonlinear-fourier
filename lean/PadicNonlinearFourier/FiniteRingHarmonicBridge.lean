import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite Commutative Ring Harmonic Bridge & Constant-1 Asymmetric $L^2$-Flattening

This module formalizes the harmonic-analytic bridge for arbitrary finite commutative rings
`R` (modelling quotient rings $R_m = \mathcal{O}_K / \varpi^m \mathcal{O}_K$ for arbitrary
finite extensions $K / \mathbb{Q}_p$, including residue characteristic $q = 2$ where non-units
prevent naive symmetric multiplicative convolutions).

## Main definitions and results

1. **Definitions & Mathlib Bridge**:
   * `addConv`, `negMeasure`, `unitMulConv`, `asymStep`, `l2NormSq`, `ringDFT`,
     `IsNondegenerateChar`.
   * `ringDFT_zmod_eq_dft` and `isNondegenerateChar_zmod_stdAddChar`: direct bridge to
     Mathlib's `ZMod.dft` and `ZMod.stdAddChar`.

2. **Preservation, Young Contraction, and Parseval**:
   * `unitMulConv_nonneg`, `unitMulConv_sum`, `asymStep_nonneg`, `asymStep_sum`.
   * `unitMulConv_l2_le`, `addConv_l2_le`, `asymStep_l2_le`.
   * `parseval_finite_ring` and `parseval_zmod_dft`.

3. **Exact Constant-1 Asymmetric Cauchy–Schwarz Reduction**:
   * `multiExpSum`, `iterAsymStep`, `biMultiExpSum`.
   * `asymmetric_cauchy_schwarz_step_const1` and `iterated_asymmetric_flattening_const1`.

4. **Terminal Bilinear Plancherel Bound & Flattening-to-Decay Theorem**:
   * `terminal_bilinear_plancherel_bound`.
   * `multilinear_expSum_bound_from_flattening` and `multilinear_expSum_power_decay`.
-/

open scoped BigOperators
open Finset

namespace PadicNonlinearFourier.FiniteRingHarmonicBridge

section Definitions

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

/-- Additive convolution on a finite commutative ring `R`. -/
def addConv (f g : R → ℝ) (x : R) : ℝ :=
  ∑ y : R, f y * g (x - y)

/-- Negation pushforward `f(-x)` of a function on `R`. -/
def negMeasure (f : R → ℝ) (x : R) : ℝ :=
  f (-x)

/-- Asymmetric unit-multiplicative convolution: `σ` is supported on units `Rˣ`,
while `μ` is defined on all of `R`. -/
def unitMulConv (σ : Rˣ → ℝ) (μ : R → ℝ) (x : R) : ℝ :=
  ∑ u : Rˣ, σ u * μ ((u⁻¹ : Rˣ).val * x)

/-- One asymmetric flattening step `(σ · μ) * (-(σ · μ))`. -/
def asymStep (σ : Rˣ → ℝ) (μ : R → ℝ) : R → ℝ :=
  addConv (unitMulConv σ μ) (negMeasure (unitMulConv σ μ))

/-- Squared $\ell^2$ norm on `R`. -/
def l2NormSq (f : R → ℝ) : ℝ :=
  ∑ x : R, (f x) ^ 2

/-- Discrete Fourier transform on a finite commutative ring `R` with respect to an
additive character `ψ : AddChar R ℂ`. -/
def ringDFT (ψ : AddChar R ℂ) (f : R → ℂ) (ξ : R) : ℂ :=
  ∑ x : R, ψ (-(ξ * x)) * f x

/-- A unitary additive character `ψ : AddChar R ℂ` satisfying full orthogonality on `R`. -/
def IsNondegenerateChar (ψ : AddChar R ℂ) : Prop :=
  (∀ x : R, ‖ψ x‖ = 1) ∧
    (∀ x : R, ∑ ξ : R, ψ (ξ * x) = if x = 0 then (Fintype.card R : ℂ) else 0)

/-- The `(r + 1)`-linear exponential sum pairing a measure `μ` on `R` with `r` unit
measures `σ : Fin r → Rˣ → ℝ` at frequency `ξ : R`. -/
def multiExpSum (ψ : AddChar R ℂ) (ξ : R) (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ) : ℂ :=
  ∑ x : R, ∑ u : Fin r → Rˣ,
    ((μ x : ℂ) * ∏ i : Fin r, (σ i (u i) : ℂ)) * ψ (-(ξ * x * ∏ i : Fin r, (u i).val))

/-- Iterated asymmetric flattening step applying `σ 0, σ 1, ..., σ (r - 1)` successively. -/
def iterAsymStep : (r : ℕ) → (Fin r → Rˣ → ℝ) → (R → ℝ) → (R → ℝ)
  | 0, _, μ => μ
  | r + 1, σ, μ => iterAsymStep r (Fin.tail σ) (asymStep (σ 0) μ)

/-- Bilinear-plus-multilinear exponential sum pairing `(μ, σ)` with `(ν, τ)`. -/
def biMultiExpSum (ψ : AddChar R ℂ) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ) : ℂ :=
  ∑ x : R, ∑ y : R, ∑ u : Fin r → Rˣ, ∑ v : Fin s → Rˣ,
    ((μ x : ℂ) * (ν y : ℂ) * (∏ i : Fin r, (σ i (u i) : ℂ)) * (∏ j : Fin s, (τ j (v j) : ℂ))) *
      ψ (-(ξ * x * y * (∏ i : Fin r, (u i).val) * (∏ j : Fin s, (v j).val)))

end Definitions

section ZModBridge

/-- On `ZMod N`, `ringDFT` with `ZMod.stdAddChar` coincides identically with `ZMod.dft`. -/
lemma ringDFT_zmod_eq_dft (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    ringDFT (ZMod.stdAddChar (N := N)) f = ZMod.dft f := by
  ext ξ
  simp only [ringDFT, ZMod.dft_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm ξ x]

/-- Mathlib's `ZMod.stdAddChar` is a nondegenerate additive character on `ZMod N`. -/
lemma isNondegenerateChar_zmod_stdAddChar (N : ℕ) [NeZero N] :
    IsNondegenerateChar (ZMod.stdAddChar (N := N)) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe (ZMod.toCircle x)
  · split_ifs with hx
    · simp [hx]
    · have hcomm :
          (∑ ξ : ZMod N, ZMod.stdAddChar (N := N) (ξ * x)) =
            ∑ ξ : ZMod N, (ZMod.stdAddChar (N := N)).mulShift x ξ := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [AddChar.mulShift_apply, mul_comm]
      rw [hcomm]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hx)

end ZModBridge

section PreservationAndYoung

variable {R : Type*} [Fintype R] [CommRing R]

omit [CommRing R] in
lemma l2NormSq_nonneg (f : R → ℝ) : 0 ≤ l2NormSq f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2NormSq_negMeasure (f : R → ℝ) : l2NormSq (negMeasure f) = l2NormSq f := by
  simpa only [l2NormSq, negMeasure] using
    Fintype.sum_equiv (Equiv.neg R) (fun x => (f (-x)) ^ 2) (fun x => (f x) ^ 2) (fun _ => rfl)

omit [Fintype R] in
lemma negMeasure_nonneg {f : R → ℝ} (hf : ∀ x, 0 ≤ f x) (x : R) :
    0 ≤ negMeasure f x :=
  hf (-x)

lemma negMeasure_sum (f : R → ℝ) : ∑ x : R, negMeasure f x = ∑ x : R, f x := by
  simpa only [negMeasure] using
    Fintype.sum_equiv (Equiv.neg R) (fun x => f (-x)) f (fun _ => rfl)

lemma addConv_nonneg {f g : R → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : R) :
    0 ≤ addConv f g x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg (x - y))

lemma addConv_sum (f g : R → ℝ) :
    ∑ x : R, addConv f g x = (∑ x : R, f x) * (∑ x : R, g x) := by
  simp only [addConv]
  rw [Finset.sum_comm]
  have hshift (y : R) : ∑ x : R, f y * g (x - y) = f y * ∑ z : R, g z := by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight y) (fun x => g (x - y)) g (fun _ => rfl)
  simp_rw [hshift, ← Finset.sum_mul]

section WithDecidableEq

variable [DecidableEq R]

lemma unitMulConv_nonneg {σ : Rˣ → ℝ} {μ : R → ℝ}
    (hσ : ∀ u, 0 ≤ σ u) (hμ : ∀ x, 0 ≤ μ x) (x : R) :
    0 ≤ unitMulConv σ μ x :=
  Finset.sum_nonneg fun u _ => mul_nonneg (hσ u) (hμ _)

lemma unitMulConv_sum (σ : Rˣ → ℝ) (μ : R → ℝ) :
    ∑ x : R, unitMulConv σ μ x = (∑ u : Rˣ, σ u) * (∑ x : R, μ x) := by
  simp only [unitMulConv]
  rw [Finset.sum_comm]
  have hmul (u : Rˣ) : ∑ x : R, σ u * μ ((u⁻¹ : Rˣ).val * x) = σ u * ∑ z : R, μ z := by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (u⁻¹).mulLeft (fun x => μ ((u⁻¹ : Rˣ).val * x)) μ (fun _ => rfl)
  simp_rw [hmul, ← Finset.sum_mul]

lemma asymStep_nonneg {σ : Rˣ → ℝ} {μ : R → ℝ}
    (hσ : ∀ u, 0 ≤ σ u) (hμ : ∀ x, 0 ≤ μ x) (x : R) :
    0 ≤ asymStep σ μ x :=
  addConv_nonneg (unitMulConv_nonneg hσ hμ) (negMeasure_nonneg (unitMulConv_nonneg hσ hμ)) x

lemma asymStep_sum (σ : Rˣ → ℝ) (μ : R → ℝ) :
    ∑ x : R, asymStep σ μ x = ((∑ u : Rˣ, σ u) * (∑ x : R, μ x)) ^ 2 := by
  rw [asymStep, addConv_sum, negMeasure_sum, unitMulConv_sum, sq]

/-- Weighted Cauchy–Schwarz helper for real sums with nonnegative weights summing to at most 1. -/
private lemma weighted_sq_le_sum_sq {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i ≤ 1) :
    (∑ i : ι, w i * a i) ^ 2 ≤ ∑ i : ι, w i * (a i) ^ 2 := by
  have hrew : ∑ i : ι, w i * a i = ∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * a i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw0 i)]
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * a i)
  have h1 : ∑ i : ι, (Real.sqrt (w i)) ^ 2 = ∑ i : ι, w i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hw0 i)
  have h2 : ∑ i : ι, (Real.sqrt (w i) * a i) ^ 2 = ∑ i : ι, w i * (a i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw0 i)]
  rw [h1, h2] at hcs
  have hnonneg : 0 ≤ ∑ i : ι, w i * (a i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg (a i))
  calc
    (∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * a i)) ^ 2
        ≤ (∑ i : ι, w i) * ∑ i : ι, w i * (a i) ^ 2 := hcs
    _ ≤ 1 * ∑ i : ι, w i * (a i) ^ 2 := mul_le_mul_of_nonneg_right hw1 hnonneg
    _ = ∑ i : ι, w i * (a i) ^ 2 := one_mul _

/-- Young $\ell^2$ contraction for asymmetric unit-multiplicative convolution. -/
theorem unitMulConv_l2_le {σ : Rˣ → ℝ} (μ : R → ℝ)
    (hσ0 : ∀ u, 0 ≤ σ u) (hσ1 : ∑ u : Rˣ, σ u ≤ 1) :
    l2NormSq (unitMulConv σ μ) ≤ l2NormSq μ := by
  have hpt (x : R) :
      (unitMulConv σ μ x) ^ 2 ≤ ∑ u : Rˣ, σ u * (μ ((u⁻¹ : Rˣ).val * x)) ^ 2 :=
    weighted_sq_le_sum_sq σ (fun u => μ ((u⁻¹ : Rˣ).val * x)) hσ0 hσ1
  calc
    l2NormSq (unitMulConv σ μ)
        ≤ ∑ x : R, ∑ u : Rˣ, σ u * (μ ((u⁻¹ : Rˣ).val * x)) ^ 2 :=
      Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ u : Rˣ, ∑ x : R, σ u * (μ ((u⁻¹ : Rˣ).val * x)) ^ 2 := Finset.sum_comm
    _ = ∑ u : Rˣ, σ u * l2NormSq μ := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (u⁻¹).mulLeft
        (fun x => (μ ((u⁻¹ : Rˣ).val * x)) ^ 2) (fun x => (μ x) ^ 2) (fun _ => rfl)
    _ = (∑ u : Rˣ, σ u) * l2NormSq μ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * l2NormSq μ := mul_le_mul_of_nonneg_right hσ1 (l2NormSq_nonneg μ)
    _ = l2NormSq μ := one_mul _

omit [DecidableEq R] in
/-- Young $\ell^2$ contraction for additive convolution against a sub-probability measure. -/
theorem addConv_l2_le (f : R → ℝ) {g : R → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∑ x : R, g x ≤ 1) :
    l2NormSq (addConv f g) ≤ l2NormSq f := by
  have hpt (x : R) :
      (addConv f g x) ^ 2 ≤ ∑ y : R, g (x - y) * (f y) ^ 2 := by
    have hcomm : addConv f g x = ∑ y : R, g (x - y) * f y := by
      simp only [addConv, mul_comm]
    rw [hcomm]
    have hsum : ∑ y : R, g (x - y) ≤ 1 := by
      have heq : ∑ y : R, g (x - y) = ∑ z : R, g z :=
        Fintype.sum_equiv (Equiv.subLeft x) (fun y => g (x - y)) g (fun _ => rfl)
      rwa [heq]
    exact weighted_sq_le_sum_sq (fun y => g (x - y)) f (fun y => hg0 (x - y)) hsum
  calc
    l2NormSq (addConv f g)
        ≤ ∑ x : R, ∑ y : R, g (x - y) * (f y) ^ 2 := Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ y : R, ∑ x : R, g (x - y) * (f y) ^ 2 := Finset.sum_comm
    _ = ∑ y : R, (∑ z : R, g z) * (f y) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight y) (fun x => g (x - y)) g (fun _ => rfl)
    _ = (∑ z : R, g z) * l2NormSq f := (Finset.mul_sum _ _ _).symm
    _ ≤ 1 * l2NormSq f := mul_le_mul_of_nonneg_right hg1 (l2NormSq_nonneg f)
    _ = l2NormSq f := one_mul _

/-- Young $\ell^2$ contraction for one asymmetric flattening step. -/
theorem asymStep_l2_le {σ : Rˣ → ℝ} {μ : R → ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : R, μ x ≤ 1)
    (hσ0 : ∀ u, 0 ≤ σ u) (hσ1 : ∑ u : Rˣ, σ u ≤ 1) :
    l2NormSq (asymStep σ μ) ≤ l2NormSq μ := by
  have hν0 : ∀ x, 0 ≤ negMeasure (unitMulConv σ μ) x :=
    negMeasure_nonneg (unitMulConv_nonneg hσ0 hμ0)
  have hν1 : ∑ x : R, negMeasure (unitMulConv σ μ) x ≤ 1 := by
    rw [negMeasure_sum, unitMulConv_sum]
    have hσ_sum_nn : 0 ≤ ∑ u : Rˣ, σ u := Finset.sum_nonneg fun u _ => hσ0 u
    have hμ_sum_nn : 0 ≤ ∑ x : R, μ x := Finset.sum_nonneg fun x _ => hμ0 x
    calc
      (∑ u : Rˣ, σ u) * (∑ x : R, μ x) ≤ 1 * 1 := mul_le_mul hσ1 hμ1 hμ_sum_nn zero_le_one
      _ = 1 := one_mul 1
  exact (addConv_l2_le (unitMulConv σ μ) hν0 hν1).trans (unitMulConv_l2_le μ hσ0 hσ1)

lemma iterAsymStep_nonneg :
    ∀ {r : ℕ} {σ : Fin r → Rˣ → ℝ} {μ : R → ℝ},
      (∀ i u, 0 ≤ σ i u) → (∀ x, 0 ≤ μ x) → ∀ x, 0 ≤ iterAsymStep r σ μ x
  | 0, _, _, _, hμ0, x => hμ0 x
  | _ + 1, _, _, hσ0, hμ0, x =>
    iterAsymStep_nonneg (fun i => hσ0 i.succ) (asymStep_nonneg (hσ0 0) hμ0) x

lemma iterAsymStep_sum_le_one :
    ∀ {r : ℕ} {σ : Fin r → Rˣ → ℝ} {μ : R → ℝ},
      (∀ i u, 0 ≤ σ i u) → (∀ i, ∑ u : Rˣ, σ i u ≤ 1) →
      (∀ x, 0 ≤ μ x) → ∑ x : R, μ x ≤ 1 →
      ∑ x : R, iterAsymStep r σ μ x ≤ 1
  | 0, _, _, _, _, _, hμ1 => hμ1
  | _ + 1, σ, μ, hσ0, hσ1, hμ0, hμ1 => by
    apply iterAsymStep_sum_le_one (fun i => hσ0 i.succ) (fun i => hσ1 i.succ)
      (asymStep_nonneg (hσ0 0) hμ0)
    rw [asymStep_sum]
    have hσ_nn : 0 ≤ ∑ u : Rˣ, σ 0 u := Finset.sum_nonneg fun u _ => hσ0 0 u
    have hμ_nn : 0 ≤ ∑ x : R, μ x := Finset.sum_nonneg fun x _ => hμ0 x
    have hprod_nn : 0 ≤ (∑ u : Rˣ, σ 0 u) * (∑ x : R, μ x) := mul_nonneg hσ_nn hμ_nn
    have hprod_le : (∑ u : Rˣ, σ 0 u) * (∑ x : R, μ x) ≤ 1 := by
      calc
        (∑ u : Rˣ, σ 0 u) * (∑ x : R, μ x) ≤ 1 * 1 :=
          mul_le_mul (hσ1 0) hμ1 hμ_nn zero_le_one
        _ = 1 := one_mul 1
    nlinarith

lemma iterAsymStep_l2_le :
    ∀ {r : ℕ} {σ : Fin r → Rˣ → ℝ} {μ : R → ℝ},
      (∀ i u, 0 ≤ σ i u) → (∀ i, ∑ u : Rˣ, σ i u ≤ 1) →
      (∀ x, 0 ≤ μ x) → ∑ x : R, μ x ≤ 1 →
      l2NormSq (iterAsymStep r σ μ) ≤ l2NormSq μ
  | 0, _, _, _, _, _, _ => le_rfl
  | _ + 1, σ, μ, hσ0, hσ1, hμ0, hμ1 => by
    have hstep_nn : ∀ x, 0 ≤ asymStep (σ 0) μ x := asymStep_nonneg (hσ0 0) hμ0
    have hstep_sum : ∑ x : R, asymStep (σ 0) μ x ≤ 1 := by
      rw [asymStep_sum]
      have hσ_nn : 0 ≤ ∑ u : Rˣ, σ 0 u := Finset.sum_nonneg fun u _ => hσ0 0 u
      have hμ_nn : 0 ≤ ∑ x : R, μ x := Finset.sum_nonneg fun x _ => hμ0 x
      have hprod_nn : 0 ≤ (∑ u : Rˣ, σ 0 u) * (∑ x : R, μ x) := mul_nonneg hσ_nn hμ_nn
      have hprod_le : (∑ u : Rˣ, σ 0 u) * (∑ x : R, μ x) ≤ 1 := by
        calc
          (∑ u : Rˣ, σ 0 u) * (∑ x : R, μ x) ≤ 1 * 1 :=
            mul_le_mul (hσ1 0) hμ1 hμ_nn zero_le_one
          _ = 1 := one_mul 1
      nlinarith
    exact (iterAsymStep_l2_le (fun i => hσ0 i.succ) (fun i => hσ1 i.succ) hstep_nn hstep_sum).trans
      (asymStep_l2_le hμ0 hμ1 (hσ0 0) (hσ1 0))

end WithDecidableEq

end PreservationAndYoung

section Parseval

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
/-- For a unitary additive character `ψ : AddChar R ℂ`, complex conjugation equals negation. -/
lemma star_addChar_eq_neg {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (x : R) :
    starRingEnd ℂ (ψ x) = ψ (-x) := by
  have hmul1 : ψ x * ψ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hmul2 : ψ x * starRingEnd ℂ (ψ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm x]
    norm_num
  have hne : ψ x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul1
    exact zero_ne_one hmul1
  exact mul_left_cancel₀ hne (hmul2.trans hmul1.symm)

/-- Parseval identity for `ringDFT` on any finite commutative ring with a nondegenerate
additive character. -/
theorem parseval_finite_ring {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (f : R → ℂ) :
    ∑ ξ : R, ‖ringDFT ψ f ξ‖ ^ 2 = (Fintype.card R : ℝ) * ∑ x : R, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq]
  have hexpand :
      (∑ ξ : R, ringDFT ψ f ξ * starRingEnd ℂ (ringDFT ψ f ξ)) =
        ∑ x : R, ∑ y : R, (f x * starRingEnd ℂ (f y)) * ∑ ξ : R, ψ (ξ * (y - x)) := by
    have h1 :
        (∑ ξ : R, ringDFT ψ f ξ * starRingEnd ℂ (ringDFT ψ f ξ)) =
          ∑ ξ : R, ∑ x : R, ∑ y : R,
            (f x * starRingEnd ℂ (f y)) * ψ (ξ * (y - x)) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [ringDFT, map_sum, map_mul]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [star_addChar_eq_neg hψ.1, neg_neg]
      have hchar : ψ (-(ξ * x)) * ψ (ξ * y) = ψ (ξ * (y - x)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        ψ (-(ξ * x)) * f x * (ψ (ξ * y) * starRingEnd ℂ (f y))
            = (f x * starRingEnd ℂ (f y)) * (ψ (-(ξ * x)) * ψ (ξ * y)) := by ring
        _ = (f x * starRingEnd ℂ (f y)) * ψ (ξ * (y - x)) := by rw [hchar]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand]
  have horth (x : R) :
      (∑ y : R, (f x * starRingEnd ℂ (f y)) * ∑ ξ : R, ψ (ξ * (y - x))) =
        (Fintype.card R : ℂ) * (f x * starRingEnd ℂ (f x)) := by
    simp only [hψ.2, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp_rw [horth, ← Finset.mul_sum]

/-- Specialization of Parseval's identity directly to Mathlib's `ZMod.dft`. -/
theorem parseval_zmod_dft (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    ∑ ξ : ZMod N, ‖ZMod.dft f ξ‖ ^ 2 = (N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have h := parseval_finite_ring (isNondegenerateChar_zmod_stdAddChar N) f
  rw [ringDFT_zmod_eq_dft, ZMod.card] at h
  exact h

end Parseval

section AsymmetricCauchySchwarz

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

/-- Inner unit-convolution identity: changing variable `z = u₀ * x` turns the `(x, u₀)` sum
into a Fourier evaluation of `unitMulConv σ₀ μ`. -/
private lemma inner_unitMulConv_expSum (ψ : AddChar R ℂ) (μ : R → ℝ) (σ₀ : Rˣ → ℝ) (η : R) :
    (∑ x : R, ∑ u₀ : Rˣ, ((μ x : ℂ) * (σ₀ u₀ : ℂ)) * ψ (-(η * x * u₀.val))) =
      ∑ z : R, (unitMulConv σ₀ μ z : ℂ) * ψ (-(η * z)) := by
  rw [Finset.sum_comm]
  have hterm (u₀ : Rˣ) :
      (∑ x : R, ((μ x : ℂ) * (σ₀ u₀ : ℂ)) * ψ (-(η * x * u₀.val))) =
        ∑ z : R, ((σ₀ u₀ : ℂ) * (μ ((u₀⁻¹ : Rˣ).val * z) : ℂ)) * ψ (-(η * z)) := by
    refine Fintype.sum_equiv u₀.mulLeft _ _ fun x => ?_
    have hinv : (u₀⁻¹ : Rˣ).val * u₀.mulLeft x = x := by
      simp [Units.mulLeft_apply, ← mul_assoc]
    have hphase : η * x * u₀.val = η * u₀.mulLeft x := by
      simp only [Units.mulLeft_apply]
      ring
    rw [hinv, hphase, mul_comm (μ x : ℂ) (σ₀ u₀ : ℂ)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [unitMulConv, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]

/-- Squaring the modulus of the Fourier evaluation of `ν` produces the Fourier evaluation
of the additive difference convolution `addConv ν (negMeasure ν)`. -/
private lemma norm_sq_expSum_eq_asymStep {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1)
    (μ : R → ℝ) (σ₀ : Rˣ → ℝ) (η : R) :
    ((‖∑ z : R, (unitMulConv σ₀ μ z : ℂ) * ψ (-(η * z))‖ ^ 2 : ℝ) : ℂ) =
      ∑ d : R, (asymStep σ₀ μ d : ℂ) * ψ (-(η * d)) := by
  set ν := unitMulConv σ₀ μ
  have hsq :
      ((‖∑ z : R, (ν z : ℂ) * ψ (-(η * z))‖ ^ 2 : ℝ) : ℂ) =
        (∑ z₁ : R, (ν z₁ : ℂ) * ψ (-(η * z₁))) *
          starRingEnd ℂ (∑ z₂ : R, (ν z₂ : ℂ) * ψ (-(η * z₂))) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have houter :
      (∑ z₁ : R, ∑ z₂ : R,
          (ν z₁ : ℂ) * ψ (-(η * z₁)) * ((ν z₂ : ℂ) * (starRingEnd ℂ) (ψ (-(η * z₂))))) =
        ∑ z₁ : R, ∑ d : R, ((ν z₁ : ℂ) * (ν (-(d - z₁)) : ℂ)) * ψ (-(η * d)) := by
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    refine Fintype.sum_equiv (Equiv.subLeft z₁) _ _ fun z₂ => ?_
    simp only [Equiv.subLeft_apply]
    rw [star_addChar_eq_neg hnorm, neg_neg]
    have hneg : -(z₁ - z₂ - z₁) = z₂ := by ring
    rw [hneg]
    have hchar : ψ (-(η * z₁)) * ψ (η * z₂) = ψ (-(η * (z₁ - z₂))) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc
      (ν z₁ : ℂ) * ψ (-(η * z₁)) * ((ν z₂ : ℂ) * ψ (η * z₂))
          = ((ν z₁ : ℂ) * (ν z₂ : ℂ)) * (ψ (-(η * z₁)) * ψ (η * z₂)) := by ring
      _ = ((ν z₁ : ℂ) * (ν z₂ : ℂ)) * ψ (-(η * (z₁ - z₂))) := by rw [hchar]
  rw [houter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [asymStep, addConv, negMeasure, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rfl

/-- Core weighted constant-1 asymmetric Cauchy–Schwarz identity and inequality over an
arbitrary finite index set `ι` with sub-probability weights `w : ι → ℝ`. -/
private lemma weighted_asymmetric_cauchy_schwarz_const1 {ι : Type*} [Fintype ι]
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1)
    (w : ι → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t : ι, w t ≤ 1)
    (φ : ι → R) (μ : R → ℝ) (σ₀ : Rˣ → ℝ) :
    let S₁ : ℂ := ∑ t : ι, (w t : ℂ) *
      (∑ x : R, ∑ u₀ : Rˣ, ((μ x : ℂ) * (σ₀ u₀ : ℂ)) * ψ (-(φ t * x * u₀.val)))
    let S₂ : ℂ := ∑ t : ι, (w t : ℂ) *
      (∑ d : R, (asymStep σ₀ μ d : ℂ) * ψ (-(φ t * d)))
    S₂ = ((∑ t : ι, w t * ‖∑ z : R, (unitMulConv σ₀ μ z : ℂ) * ψ (-(φ t * z))‖ ^ 2 : ℝ) : ℂ) ∧
      0 ≤ S₂.re ∧ S₂.im = 0 ∧ ‖S₁‖ ^ 2 ≤ S₂.re ∧ ‖S₁‖ ^ 2 ≤ ‖S₂‖ := by
  intro S₁ S₂
  set A : ι → ℂ := fun t => ∑ z : R, (unitMulConv σ₀ μ z : ℂ) * ψ (-(φ t * z))
  have hS₁ : S₁ = ∑ t : ι, (w t : ℂ) * A t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [inner_unitMulConv_expSum]
  have hS₂ : S₂ = ((∑ t : ι, w t * ‖A t‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rw [← Complex.ofReal_pow]
    exact (norm_sq_expSum_eq_asymStep hnorm μ σ₀ (φ t)).symm
  have hre : S₂.re = ∑ t : ι, w t * ‖A t‖ ^ 2 := by
    rw [hS₂, Complex.ofReal_re]
  have him : S₂.im = 0 := by
    rw [hS₂, Complex.ofReal_im]
  have hnn : 0 ≤ S₂.re := by
    rw [hre]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hw0 t) (sq_nonneg _)
  have hnorm_S₂ : ‖S₂‖ = S₂.re := by
    rw [hre, hS₂, Complex.norm_real, Real.norm_of_nonneg (by rwa [← hre])]
  have hS₁_le : ‖S₁‖ ≤ ∑ t : ι, w t * ‖A t‖ := by
    rw [hS₁]
    calc
      ‖∑ t : ι, (w t : ℂ) * A t‖ ≤ ∑ t : ι, ‖(w t : ℂ) * A t‖ := norm_sum_le _ _
      _ = ∑ t : ι, w t * ‖A t‖ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 t)]
  have hcs : ‖S₁‖ ^ 2 ≤ S₂.re := by
    rw [hre]
    calc
      ‖S₁‖ ^ 2 ≤ (∑ t : ι, w t * ‖A t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hS₁_le 2
      _ ≤ ∑ t : ι, w t * ‖A t‖ ^ 2 :=
        weighted_sq_le_sum_sq w (fun t => ‖A t‖) hw0 hw1
  refine ⟨hS₂, hnn, him, hcs, ?_⟩
  rwa [hnorm_S₂]

/-- Product of sub-probability sums over `Fin r` is at most 1. -/
private lemma prod_unit_weights_sum_le_one {r : ℕ} {σ : Fin r → Rˣ → ℝ}
    (hσ0 : ∀ i u, 0 ≤ σ i u) (hσ1 : ∀ i, ∑ u : Rˣ, σ i u ≤ 1) :
    ∑ u : Fin r → Rˣ, ∏ i : Fin r, σ i (u i) ≤ 1 := by
  have hrew : (∑ u : Fin r → Rˣ, ∏ i : Fin r, σ i (u i)) = ∏ i : Fin r, ∑ u : Rˣ, σ i u :=
    (Fintype.prod_sum σ).symm
  rw [hrew]
  exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun u _ => hσ0 i u) (fun i _ => hσ1 i)

/-- Splitting a tuple `Fin (r + 1) → α` into its head and tail. -/
private def finSuccEquiv (α : Type*) (r : ℕ) : (Fin (r + 1) → α) ≃ α × (Fin r → α) where
  toFun u := (u 0, Fin.tail u)
  invFun p := Fin.cons p.1 p.2
  left_inv u := Fin.cons_self_tail u
  right_inv p := by
    cases p with
    | mk a f =>
      simp only [Fin.cons_zero, Fin.tail_cons]

/-- Rewrite `multiExpSum` with `Fin.cons σ₀ σ` into weighted form over `Fin r → Rˣ`. -/
private lemma multiExpSum_cons_eq (ψ : AddChar R ℂ) (ξ : R) (μ : R → ℝ)
    {r : ℕ} (σ₀ : Rˣ → ℝ) (σ : Fin r → Rˣ → ℝ) :
    multiExpSum ψ ξ μ (Fin.cons σ₀ σ) =
      ∑ u' : Fin r → Rˣ, (∏ i : Fin r, σ i (u' i) : ℝ) *
        (∑ x : R, ∑ u₀ : Rˣ, ((μ x : ℂ) * (σ₀ u₀ : ℂ)) *
          ψ (-((ξ * ∏ i : Fin r, (u' i).val) * x * u₀.val))) := by
  unfold multiExpSum
  rw [Finset.sum_comm]
  have hsplit :
      (∑ u : Fin (r + 1) → Rˣ, ∑ x : R,
          ((μ x : ℂ) * ∏ i : Fin (r + 1), ((Fin.cons σ₀ σ : Fin (r + 1) → Rˣ → ℝ) i (u i) : ℂ)) *
            ψ (-(ξ * x * ∏ i : Fin (r + 1), (u i).val))) =
        ∑ p : Rˣ × (Fin r → Rˣ), ∑ x : R,
          ((μ x : ℂ) * ((σ₀ p.1 : ℂ) * ∏ i : Fin r, (σ i (p.2 i) : ℂ))) *
            ψ (-(ξ * x * (p.1.val * ∏ i : Fin r, (p.2 i).val))) := by
    refine (Fintype.sum_equiv (finSuccEquiv Rˣ r) _ _ fun u => ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail]
  rw [hsplit, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  push_cast
  have hphase : ξ * x * (u₀.val * ∏ i : Fin r, (u' i).val) =
      (ξ * ∏ i : Fin r, (u' i).val) * x * u₀.val := by ring
  rw [hphase]
  ring

/-- Rewrite `multiExpSum` into weighted form over `Fin r → Rˣ`. -/
private lemma multiExpSum_eq_weighted (ψ : AddChar R ℂ) (ξ : R) (μ : R → ℝ)
    {r : ℕ} (σ : Fin r → Rˣ → ℝ) :
    multiExpSum ψ ξ μ σ =
      ∑ u' : Fin r → Rˣ, (∏ i : Fin r, σ i (u' i) : ℝ) *
        (∑ d : R, (μ d : ℂ) * ψ (-((ξ * ∏ i : Fin r, (u' i).val) * d))) := by
  unfold multiExpSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  push_cast
  have hphase : ξ * d * ∏ i : Fin r, (u' i).val =
      (ξ * ∏ i : Fin r, (u' i).val) * d := by ring
  rw [hphase]
  ring

/-- **Exact Constant-1 Asymmetric Cauchy–Schwarz Reduction Step** (real-part form, also
showing `multiExpSum ψ ξ (asymStep σ₀ μ) σ` is real and nonnegative). -/
theorem asymmetric_cauchy_schwarz_step_const1
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1)
    (ξ : R) (μ : R → ℝ) (σ₀ : Rˣ → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (hσ0 : ∀ i u, 0 ≤ σ i u) (hσ1 : ∀ i, ∑ u : Rˣ, σ i u ≤ 1) :
    ‖multiExpSum ψ ξ μ (Fin.cons σ₀ σ)‖ ^ 2 ≤ (multiExpSum ψ ξ (asymStep σ₀ μ) σ).re ∧
      0 ≤ (multiExpSum ψ ξ (asymStep σ₀ μ) σ).re ∧
      (multiExpSum ψ ξ (asymStep σ₀ μ) σ).im = 0 ∧
      ‖multiExpSum ψ ξ μ (Fin.cons σ₀ σ)‖ ^ 2 ≤ ‖multiExpSum ψ ξ (asymStep σ₀ μ) σ‖ := by
  have hw0 : ∀ u' : Fin r → Rˣ, 0 ≤ ∏ i : Fin r, σ i (u' i) :=
    fun u' => Finset.prod_nonneg fun i _ => hσ0 i (u' i)
  have hw1 : ∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i) ≤ 1 :=
    prod_unit_weights_sum_le_one hσ0 hσ1
  have hcore := weighted_asymmetric_cauchy_schwarz_const1 hnorm
    (fun u' : Fin r → Rˣ => ∏ i : Fin r, σ i (u' i)) hw0 hw1
    (fun u' : Fin r → Rˣ => ξ * ∏ i : Fin r, (u' i).val) μ σ₀
  rcases hcore with ⟨_, hnn, him, hre, hnm⟩
  rw [← multiExpSum_cons_eq] at hre hnm
  rw [← multiExpSum_eq_weighted] at hnn him hre hnm
  exact ⟨hre, hnn, him, hnm⟩

/-- Symmetry of `biMultiExpSum` exchanging `(μ, σ)` with `(ν, τ)`. -/
lemma biMultiExpSum_symm (ψ : AddChar R ℂ) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ) :
    biMultiExpSum ψ ξ μ σ ν τ = biMultiExpSum ψ ξ ν τ μ σ := by
  unfold biMultiExpSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  have hphase :
      ξ * x * y * (∏ i : Fin r, (u i).val) * (∏ j : Fin s, (v j).val) =
        ξ * y * x * (∏ j : Fin s, (v j).val) * (∏ i : Fin r, (u i).val) := by ring
  rw [hphase]
  ring

/-- Collapse of `biMultiExpSum` when both unit-measure tuples are empty (`r = s = 0`). -/
lemma biMultiExpSum_zero_zero (ψ : AddChar R ℂ) (ξ : R) (μ ν : R → ℝ) :
    biMultiExpSum ψ ξ μ Fin.elim0 ν Fin.elim0 =
      ∑ x : R, ∑ y : R, (μ x : ℂ) * (ν y : ℂ) * ψ (-(ξ * x * y)) := by
  unfold biMultiExpSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp

/-- Rewrite `biMultiExpSum` with `Fin.cons σ₀ σ` into weighted form over `R × (Fin r → Rˣ) × (Fin s → Rˣ)`. -/
private lemma biMultiExpSum_cons_left_eq (ψ : AddChar R ℂ) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ₀ : Rˣ → ℝ) (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ) :
    biMultiExpSum ψ ξ μ (Fin.cons σ₀ σ) ν τ =
      ∑ p : R × (Fin r → Rˣ) × (Fin s → Rˣ),
        ((ν p.1 * (∏ i : Fin r, σ i (p.2.1 i)) * (∏ j : Fin s, τ j (p.2.2 j)) : ℝ) : ℂ) *
          (∑ x : R, ∑ u₀ : Rˣ, ((μ x : ℂ) * (σ₀ u₀ : ℂ)) *
            ψ (-((ξ * p.1 * (∏ i : Fin r, (p.2.1 i).val) * (∏ j : Fin s, (p.2.2 j).val)) *
              x * u₀.val))) := by
  unfold biMultiExpSum
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit :
      (∑ x : R, ∑ u : Fin (r + 1) → Rˣ, ∑ v : Fin s → Rˣ,
          ((μ x : ℂ) * (ν y : ℂ) *
              (∏ i : Fin (r + 1), ((Fin.cons σ₀ σ : Fin (r + 1) → Rˣ → ℝ) i (u i) : ℂ)) *
              (∏ j : Fin s, (τ j (v j) : ℂ))) *
            ψ (-(ξ * x * y * (∏ i : Fin (r + 1), (u i).val) * (∏ j : Fin s, (v j).val)))) =
        ∑ x : R, ∑ q : Rˣ × (Fin r → Rˣ), ∑ v : Fin s → Rˣ,
          ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ q.1 : ℂ) * ∏ i : Fin r, (σ i (q.2 i) : ℂ)) *
              (∏ j : Fin s, (τ j (v j) : ℂ))) *
            ψ (-(ξ * x * y * (q.1.val * ∏ i : Fin r, (q.2 i).val) * (∏ j : Fin s, (v j).val))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv (finSuccEquiv Rˣ r) _ _ fun u => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail]
  rw [hsplit]
  simp_rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  have hswap :
      (∑ x : R, ∑ u₀ : Rˣ, ∑ v : Fin s → Rˣ,
          ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ u₀ : ℂ) * ∏ i : Fin r, (σ i (u' i) : ℂ)) *
              (∏ j : Fin s, (τ j (v j) : ℂ))) *
            ψ (-(ξ * x * y * (u₀.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val)))) =
        ∑ v : Fin s → Rˣ, ∑ x : R, ∑ u₀ : Rˣ,
          ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ u₀ : ℂ) * ∏ i : Fin r, (σ i (u' i) : ℂ)) *
              (∏ j : Fin s, (τ j (v j) : ℂ))) *
            ψ (-(ξ * x * y * (u₀.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val))) := by
    have h1 :
        (∑ x : R, ∑ u₀ : Rˣ, ∑ v : Fin s → Rˣ,
            ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ u₀ : ℂ) * ∏ i : Fin r, (σ i (u' i) : ℂ)) *
                (∏ j : Fin s, (τ j (v j) : ℂ))) *
              ψ (-(ξ * x * y * (u₀.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val)))) =
          ∑ x : R, ∑ v : Fin s → Rˣ, ∑ u₀ : Rˣ,
            ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ u₀ : ℂ) * ∏ i : Fin r, (σ i (u' i) : ℂ)) *
                (∏ j : Fin s, (τ j (v j) : ℂ))) *
              ψ (-(ξ * x * y * (u₀.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val))) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  push_cast
  have hphase :
      ξ * x * y * (u₀.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val) =
        ξ * y * (∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val) * x * u₀.val := by ring
  rw [hphase]
  ring

/-- Rewrite `biMultiExpSum` into weighted form over `R × (Fin r → Rˣ) × (Fin s → Rˣ)`. -/
private lemma biMultiExpSum_left_eq_weighted (ψ : AddChar R ℂ) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ) :
    biMultiExpSum ψ ξ μ σ ν τ =
      ∑ p : R × (Fin r → Rˣ) × (Fin s → Rˣ),
        ((ν p.1 * (∏ i : Fin r, σ i (p.2.1 i)) * (∏ j : Fin s, τ j (p.2.2 j)) : ℝ) : ℂ) *
          (∑ d : R, (μ d : ℂ) *
            ψ (-((ξ * p.1 * (∏ i : Fin r, (p.2.1 i).val) * (∏ j : Fin s, (p.2.2 j).val)) * d))) := by
  unfold biMultiExpSum
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  push_cast
  have hphase :
      ξ * d * y * (∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val) =
        ξ * y * (∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val) * d := by ring
  rw [hphase]
  ring

/-- Single-step constant-1 Cauchy–Schwarz reduction on the left factor of `biMultiExpSum`. -/
lemma biMultiExpSum_step_left_const1
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ₀ : Rˣ → ℝ) (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ)
    (hσ0 : ∀ i u, 0 ≤ σ i u) (hσ1 : ∀ i, ∑ u : Rˣ, σ i u ≤ 1)
    (hν0 : ∀ y, 0 ≤ ν y) (hν1 : ∑ y : R, ν y ≤ 1)
    (hτ0 : ∀ j v, 0 ≤ τ j v) (hτ1 : ∀ j, ∑ v : Rˣ, τ j v ≤ 1) :
    ‖biMultiExpSum ψ ξ μ (Fin.cons σ₀ σ) ν τ‖ ^ 2 ≤
      ‖biMultiExpSum ψ ξ (asymStep σ₀ μ) σ ν τ‖ := by
  let w : R × (Fin r → Rˣ) × (Fin s → Rˣ) → ℝ :=
    fun p => ν p.1 * (∏ i : Fin r, σ i (p.2.1 i)) * (∏ j : Fin s, τ j (p.2.2 j))
  have hw0 : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg
      (mul_nonneg (hν0 p.1) (Finset.prod_nonneg fun i _ => hσ0 i (p.2.1 i)))
      (Finset.prod_nonneg fun j _ => hτ0 j (p.2.2 j))
  have hw1 : ∑ p, w p ≤ 1 := by
    have hfactor :
        (∑ p : R × (Fin r → Rˣ) × (Fin s → Rˣ), w p) =
          (∑ y : R, ν y) * (∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i)) *
            (∑ v : Fin s → Rˣ, ∏ j : Fin s, τ j (v j)) := by
      simp only [w, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor]
    have hν_nn : 0 ≤ ∑ y : R, ν y := Finset.sum_nonneg fun y _ => hν0 y
    have hσ_nn : 0 ≤ ∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i) :=
      Finset.sum_nonneg fun u' _ => Finset.prod_nonneg fun i _ => hσ0 i (u' i)
    have hτ_nn : 0 ≤ ∑ v : Fin s → Rˣ, ∏ j : Fin s, τ j (v j) :=
      Finset.sum_nonneg fun v _ => Finset.prod_nonneg fun j _ => hτ0 j (v j)
    have hσ_le : ∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i) ≤ 1 :=
      prod_unit_weights_sum_le_one hσ0 hσ1
    have hτ_le : ∑ v : Fin s → Rˣ, ∏ j : Fin s, τ j (v j) ≤ 1 :=
      prod_unit_weights_sum_le_one hτ0 hτ1
    have h12 : (∑ y : R, ν y) * (∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i)) ≤ 1 := by
      calc
        (∑ y : R, ν y) * (∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i))
            ≤ 1 * 1 := mul_le_mul hν1 hσ_le hσ_nn zero_le_one
        _ = 1 := one_mul 1
    calc
      (∑ y : R, ν y) * (∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i)) *
          (∑ v : Fin s → Rˣ, ∏ j : Fin s, τ j (v j))
          ≤ 1 * 1 := mul_le_mul h12 hτ_le hτ_nn zero_le_one
      _ = 1 := one_mul 1
  have hcore := weighted_asymmetric_cauchy_schwarz_const1 hnorm w hw0 hw1
    (fun p => ξ * p.1 * (∏ i : Fin r, (p.2.1 i).val) * (∏ j : Fin s, (p.2.2 j).val)) μ σ₀
  have hnm := hcore.2.2.2.2
  rw [← biMultiExpSum_cons_left_eq, ← biMultiExpSum_left_eq_weighted] at hnm
  exact hnm

/-- Iterated constant-1 asymmetric flattening on the left factor of `biMultiExpSum`. -/
theorem iterated_asymmetric_flattening_left_const1
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (ξ : R)
    {r : ℕ} :
    ∀ (μ : R → ℝ) (σ : Fin r → Rˣ → ℝ) (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ),
      (∀ i u, 0 ≤ σ i u) → (∀ i, ∑ u : Rˣ, σ i u ≤ 1) →
      (∀ y, 0 ≤ ν y) → ∑ y : R, ν y ≤ 1 →
      (∀ j v, 0 ≤ τ j v) → (∀ j, ∑ v : Rˣ, τ j v ≤ 1) →
      ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ r) ≤
        ‖biMultiExpSum ψ ξ (iterAsymStep r σ μ) Fin.elim0 ν τ‖ := by
  induction r with
  | zero =>
    intro μ σ ν s τ _ _ _ _ _ _
    have hσ : σ = Fin.elim0 := Subsingleton.elim σ Fin.elim0
    simp [iterAsymStep, hσ]
  | succ r ih =>
    intro μ σ ν s τ hσ0 hσ1 hν0 hν1 hτ0 hτ1
    have hstep :
        ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ 2 ≤
          ‖biMultiExpSum ψ ξ (asymStep (σ 0) μ) (Fin.tail σ) ν τ‖ := by
      have hcons : Fin.cons (σ 0) (Fin.tail σ) = σ := Fin.cons_self_tail σ
      rw [← hcons]
      exact biMultiExpSum_step_left_const1 hnorm ξ μ (σ 0) (Fin.tail σ) ν τ
        (fun i => hσ0 i.succ) (fun i => hσ1 i.succ) hν0 hν1 hτ0 hτ1
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    calc
      ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ (r + 1))
          = (‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ 2) ^ (2 ^ r) := by rw [hpow, pow_mul]
      _ ≤ ‖biMultiExpSum ψ ξ (asymStep (σ 0) μ) (Fin.tail σ) ν τ‖ ^ (2 ^ r) :=
        pow_le_pow_left₀ (sq_nonneg _) hstep (2 ^ r)
      _ ≤ ‖biMultiExpSum ψ ξ (iterAsymStep r (Fin.tail σ) (asymStep (σ 0) μ)) Fin.elim0 ν τ‖ :=
        ih (asymStep (σ 0) μ) (Fin.tail σ) ν τ
          (fun i => hσ0 i.succ) (fun i => hσ1 i.succ) hν0 hν1 hτ0 hτ1
      _ = ‖biMultiExpSum ψ ξ (iterAsymStep (r + 1) σ μ) Fin.elim0 ν τ‖ := rfl

/-- **Two-Sided Iterated Constant-1 Asymmetric Flattening**: flattens `(μ, σ)` on the left
in `r` steps and `(ν, τ)` on the right in `s` steps, with exact constant `1`. -/
theorem iterated_asymmetric_flattening_const1
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : R, μ x ≤ 1)
    (hσ0 : ∀ i u, 0 ≤ σ i u) (hσ1 : ∀ i, ∑ u : Rˣ, σ i u ≤ 1)
    (hν0 : ∀ y, 0 ≤ ν y) (hν1 : ∑ y : R, ν y ≤ 1)
    (hτ0 : ∀ j v, 0 ≤ τ j v) (hτ1 : ∀ j, ∑ v : Rˣ, τ j v ≤ 1) :
    ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ (r + s)) ≤
      ‖biMultiExpSum ψ ξ (iterAsymStep r σ μ) Fin.elim0 (iterAsymStep s τ ν) Fin.elim0‖ := by
  have hleft := iterated_asymmetric_flattening_left_const1 hnorm ξ μ σ ν τ
    hσ0 hσ1 hν0 hν1 hτ0 hτ1
  have hμr0 : ∀ x, 0 ≤ iterAsymStep r σ μ x := iterAsymStep_nonneg hσ0 hμ0
  have hμr1 : ∑ x : R, iterAsymStep r σ μ x ≤ 1 := iterAsymStep_sum_le_one hσ0 hσ1 hμ0 hμ1
  have hright := iterated_asymmetric_flattening_left_const1 hnorm ξ ν τ (iterAsymStep r σ μ)
    Fin.elim0 hτ0 hτ1 hμr0 hμr1 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  calc
    ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ (r + s))
        = (‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ r)) ^ (2 ^ s) := by
          rw [← pow_mul, ← pow_add]
    _ ≤ ‖biMultiExpSum ψ ξ (iterAsymStep r σ μ) Fin.elim0 ν τ‖ ^ (2 ^ s) :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hleft (2 ^ s)
    _ = ‖biMultiExpSum ψ ξ ν τ (iterAsymStep r σ μ) Fin.elim0‖ ^ (2 ^ s) := by
      rw [biMultiExpSum_symm]
    _ ≤ ‖biMultiExpSum ψ ξ (iterAsymStep s τ ν) Fin.elim0 (iterAsymStep r σ μ) Fin.elim0‖ :=
      hright
    _ = ‖biMultiExpSum ψ ξ (iterAsymStep r σ μ) Fin.elim0 (iterAsymStep s τ ν) Fin.elim0‖ := by
      rw [biMultiExpSum_symm]

end AsymmetricCauchySchwarz

section TerminalPlancherelAndDecay

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

/-- **Terminal Bilinear Plancherel Bound**: for a nondegenerate additive character `ψ` and
a unit frequency `ξ : Rˣ`, the bilinear exponential sum is bounded by
`(|R| · ‖μ‖₂² · ‖ν‖₂²)^(1/2)`. -/
theorem terminal_bilinear_plancherel_bound
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (ξ : Rˣ) (μ ν : R → ℝ) :
    ‖∑ x : R, ∑ y : R, (μ x : ℂ) * (ν y : ℂ) * ψ (-(ξ.val * x * y))‖ ^ 2 ≤
      (Fintype.card R : ℝ) * l2NormSq μ * l2NormSq ν := by
  have hrew :
      (∑ x : R, ∑ y : R, (μ x : ℂ) * (ν y : ℂ) * ψ (-(ξ.val * x * y))) =
        ∑ y : R, (ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ringDFT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hphase : ξ.val * x * y = ξ.val * y * x := by ring
    rw [hphase]
    ring
  rw [hrew]
  have htri :
      ‖∑ y : R, (ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ≤
        ∑ y : R, |ν y| * ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ := by
    calc
      ‖∑ y : R, (ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖
          ≤ ∑ y : R, ‖(ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ :=
        norm_sum_le _ _
      _ = ∑ y : R, |ν y| * ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R)
    (fun y => |ν y|) (fun y => ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖)
  have hν_sq : ∑ y : R, |ν y| ^ 2 = l2NormSq ν := by
    refine Finset.sum_congr rfl fun y _ => sq_abs (ν y)
  have hdft_sq :
      ∑ y : R, ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2 =
        (Fintype.card R : ℝ) * l2NormSq μ := by
    have hbij :
        ∑ y : R, ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2 =
          ∑ η : R, ‖ringDFT ψ (fun x => (μ x : ℂ)) η‖ ^ 2 :=
      Fintype.sum_equiv ξ.mulLeft
        (fun y => ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2)
        (fun η => ‖ringDFT ψ (fun x => (μ x : ℂ)) η‖ ^ 2)
        (fun _ => rfl)
    rw [hbij, parseval_finite_ring hψ]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    ‖∑ y : R, (ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2
        ≤ (∑ y : R, |ν y| * ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ y : R, |ν y| ^ 2) * ∑ y : R, ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2 := hcs
    _ = l2NormSq ν * ((Fintype.card R : ℝ) * l2NormSq μ) := by rw [hν_sq, hdft_sq]
    _ = (Fintype.card R : ℝ) * l2NormSq μ * l2NormSq ν := by ring

/-- **End-to-End Conditional Flattening-to-Bound Theorem**:
Combines `r + s` constant-1 asymmetric Cauchy–Schwarz reductions with the terminal
bilinear Plancherel bound at unit frequency `ξ : Rˣ`. -/
theorem multilinear_expSum_bound_from_flattening
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (ξ : Rˣ)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : R, μ x ≤ 1)
    (hσ0 : ∀ i u, 0 ≤ σ i u) (hσ1 : ∀ i, ∑ u : Rˣ, σ i u ≤ 1)
    (hν0 : ∀ y, 0 ≤ ν y) (hν1 : ∑ y : R, ν y ≤ 1)
    (hτ0 : ∀ j v, 0 ≤ τ j v) (hτ1 : ∀ j, ∑ v : Rˣ, τ j v ≤ 1) :
    ‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ^ (2 ^ (r + s + 1)) ≤
      (Fintype.card R : ℝ) * l2NormSq (iterAsymStep r σ μ) * l2NormSq (iterAsymStep s τ ν) := by
  have hflat := iterated_asymmetric_flattening_const1 hψ.1 ξ.val μ σ ν τ
    hμ0 hμ1 hσ0 hσ1 hν0 hν1 hτ0 hτ1
  have hplanch := terminal_bilinear_plancherel_bound hψ ξ
    (iterAsymStep r σ μ) (iterAsymStep s τ ν)
  have hpow : 2 ^ (r + s + 1) = 2 ^ (r + s) * 2 := by ring
  calc
    ‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ^ (2 ^ (r + s + 1))
        = (‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ^ (2 ^ (r + s))) ^ 2 := by rw [hpow, pow_mul]
    _ ≤ ‖biMultiExpSum ψ ξ.val (iterAsymStep r σ μ) Fin.elim0
          (iterAsymStep s τ ν) Fin.elim0‖ ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hflat 2
    _ = ‖∑ x : R, ∑ y : R,
          (iterAsymStep r σ μ x : ℂ) * (iterAsymStep s τ ν y : ℂ) *
            ψ (-(ξ.val * x * y))‖ ^ 2 := by
      rw [biMultiExpSum_zero_zero]
    _ ≤ (Fintype.card R : ℝ) * l2NormSq (iterAsymStep r σ μ) * l2NormSq (iterAsymStep s τ ν) :=
      hplanch

/-- **Flattening-to-Power-Decay Corollary**:
If `r` asymmetric flattening steps flatten `μ` to $\ell^2$-energy $\le |R|^{-1+\alpha}$
and `s` steps flatten `ν` to $\ell^2$-energy $\le |R|^{-1+\alpha}$, then the multilinear
exponential sum at any unit frequency `ξ : Rˣ` satisfies
`‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ≤ |R|^{-(1 - 2α) / 2^{r + s + 1}}`.
When `α < 1/2`, the exponent is strictly negative; in particular, for `r = s` and `α = 1/4`,
this yields the exact decay exponent `-1 / (4 · 2^{2r})`. -/
theorem multilinear_expSum_power_decay
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (ξ : Rˣ)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ)
    (α : ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : R, μ x ≤ 1)
    (hσ0 : ∀ i u, 0 ≤ σ i u) (hσ1 : ∀ i, ∑ u : Rˣ, σ i u ≤ 1)
    (hν0 : ∀ y, 0 ≤ ν y) (hν1 : ∑ y : R, ν y ≤ 1)
    (hτ0 : ∀ j v, 0 ≤ τ j v) (hτ1 : ∀ j, ∑ v : Rˣ, τ j v ≤ 1)
    (hμ_flat : l2NormSq (iterAsymStep r σ μ) ≤ (Fintype.card R : ℝ) ^ (-(1 : ℝ) + α))
    (hν_flat : l2NormSq (iterAsymStep s τ ν) ≤ (Fintype.card R : ℝ) ^ (-(1 : ℝ) + α)) :
    ‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ≤
      (Fintype.card R : ℝ) ^ (-(1 - 2 * α) / (2 ^ (r + s + 1) : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨ξ.val⟩
  have hbound := multilinear_expSum_bound_from_flattening hψ ξ μ σ ν τ
    hμ0 hμ1 hσ0 hσ1 hν0 hν1 hτ0 hτ1
  set N : ℝ := (Fintype.card R : ℝ)
  set K : ℕ := 2 ^ (r + s + 1)
  have hK_ne : K ≠ 0 := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hrpow_nn : 0 ≤ N ^ (-(1 : ℝ) + α) := Real.rpow_nonneg hcard_pos.le _
  have hstep1 :
      N * l2NormSq (iterAsymStep r σ μ) * l2NormSq (iterAsymStep s τ ν) ≤
        N * N ^ (-(1 : ℝ) + α) * N ^ (-(1 : ℝ) + α) := by
    have h1 : N * l2NormSq (iterAsymStep r σ μ) ≤ N * N ^ (-(1 : ℝ) + α) :=
      mul_le_mul_of_nonneg_left hμ_flat hcard_pos.le
    exact mul_le_mul h1 hν_flat (l2NormSq_nonneg _) (mul_nonneg hcard_pos.le hrpow_nn)
  have hstep2 :
      N * N ^ (-(1 : ℝ) + α) * N ^ (-(1 : ℝ) + α) = N ^ (-(1 - 2 * α)) := by
    calc
      N * N ^ (-(1 : ℝ) + α) * N ^ (-(1 : ℝ) + α)
          = N ^ (1 : ℝ) * N ^ (-(1 : ℝ) + α) * N ^ (-(1 : ℝ) + α) := by rw [Real.rpow_one]
      _ = N ^ (1 + (-(1 : ℝ) + α) + (-(1 : ℝ) + α)) := by
        rw [← Real.rpow_add hcard_pos, ← Real.rpow_add hcard_pos]
      _ = N ^ (-(1 - 2 * α)) := by congr 1; ring
  have hstep3 :
      (N ^ (-(1 - 2 * α) / (K : ℝ))) ^ K = N ^ (-(1 - 2 * α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le,
      div_mul_cancel₀ _ hK_pos.ne']
  have hpow_le :
      ‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ^ K ≤ (N ^ (-(1 - 2 * α) / (K : ℝ))) ^ K := by
    calc
      ‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ^ K
          ≤ N * l2NormSq (iterAsymStep r σ μ) * l2NormSq (iterAsymStep s τ ν) := hbound
      _ ≤ N * N ^ (-(1 : ℝ) + α) * N ^ (-(1 : ℝ) + α) := hstep1
      _ = N ^ (-(1 - 2 * α)) := hstep2
      _ = (N ^ (-(1 - 2 * α) / (K : ℝ))) ^ K := hstep3.symm
  have hcast : (K : ℝ) = (2 ^ (r + s + 1) : ℝ) := by
    simp [K]
  rw [← hcast]
  exact le_of_pow_le_pow_left₀ hK_ne (Real.rpow_nonneg hcard_pos.le _) hpow_le

end TerminalPlancherelAndDecay

end PadicNonlinearFourier.FiniteRingHarmonicBridge
