import PadicNonlinearFourier.UltrametricDEL
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Instances.ZMod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# End-to-End $\mu$-a.e. Base-$p$ Normality on $\mathbb{Z}_p$ from Power-Law $p$-Adic Fourier Decay

This module formalizes Theorem 1.6(a) end-to-end on actual `MeasureTheory.Measure ℤ_[p]`,
building directly on `PadicNonlinearFourier.UltrametricDEL`:

1. Locally-constant continuity and Borel measurability of `PadicInt.toZModPow`.
2. Exact $p$-adic dual characters `padicChar`, Fourier transform `padicFourier`, rational
   dual frequencies `dualFreq`, shifted cylinder observables `padicShiftedObs`, lifting,
   conjugation, norm bounds, and finite Fourier expansion.
3. Off-diagonal correlation decay (`padic_correlation_decay`) and $O(1/N)$ $L^2$-variance
   bound (`padic_birkhoff_L2_variance_bound`) via `UltrametricDEL.del_variance_O_inv_N`.
4. Almost-everywhere Birkhoff convergence to zero (`padic_birkhoff_tendsto_zero_ae`) via
   Markov + Borel–Cantelli along squares + uniform subsequence bridging, yielding flagship
   Theorem 1.6(a) (`padic_base_p_normal_all_cylinders_ae`): $\mu$-a.e. base-$p$ normality
   across all block lengths `L ≥ 1` and all digit blocks `a : ZMod (p ^ L)`.
-/

namespace PadicNonlinearFourier.PadicNormalityAE

open scoped Real ENNReal
open Finset MeasureTheory Filter

/-! ### Section 1: Locally-Constant Continuity & Measurability of `PadicInt.toZModPow` -/

/-- `PadicInt.toZModPow M` is locally constant, hence continuous into the discrete space
`ZMod (p ^ M)`. -/
theorem continuous_toZModPow (p : ℕ) [Fact p.Prime] (M : ℕ) :
    Continuous (PadicInt.toZModPow (p := p) M : ℤ_[p] → ZMod (p ^ M)) := by
  rw [continuous_discrete_rng]
  intro b
  rw [Metric.isOpen_iff]
  intro x hx
  have hε : (0 : ℝ) < (p : ℝ) ^ (-(M : ℤ)) :=
    zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  refine ⟨(p : ℝ) ^ (-(M : ℤ)), hε, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hmem : y - x ∈ Ideal.span {(p : ℤ_[p]) ^ M} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) M).mp hy.le
  rw [← PadicInt.ker_toZModPow (p := p) M, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  simpa [Set.mem_preimage, Set.mem_singleton_iff, hmem] using hx

/-- `PadicInt.toZModPow M` is Borel measurable on `ℤ_[p]`. -/
theorem measurable_toZModPow (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (M : ℕ) :
    Measurable (PadicInt.toZModPow (p := p) M : ℤ_[p] → ZMod (p ^ M)) := by
  intro s _
  exact ((isOpen_discrete s).preimage (continuous_toZModPow p M)).measurableSet

/-! ### Section 2: Exact $p$-Adic Dual Characters, Fourier Transform, and Shifted Observables -/

/-- The additive $p$-adic dual character of level `M` and frequency `ξ : ZMod (p ^ M)` on `ℤ_[p]`. -/
noncomputable def padicChar (p : ℕ) [Fact p.Prime] (M : ℕ) (ξ : ZMod (p ^ M)) (x : ℤ_[p]) : ℂ :=
  ZMod.stdAddChar (N := p ^ M) (ξ * PadicInt.toZModPow (p := p) M x)

/-- The $p$-adic Fourier coefficient of a measure `μ` on `ℤ_[p]` at level `M` and frequency `ξ`. -/
noncomputable def padicFourier (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) (M : ℕ) (ξ : ZMod (p ^ M)) : ℂ :=
  ∫ x : ℤ_[p], padicChar p M ξ x ∂μ

/-- The exact rational dual frequency `ξ.val / p ^ M` inside `ℚ_[p]`. -/
noncomputable def dualFreq (p : ℕ) [Fact p.Prime] (M : ℕ) (ξ : ZMod (p ^ M)) : ℚ_[p] :=
  (ξ.val : ℚ_[p]) / ((p : ℚ_[p]) ^ M)

/-- The `n`-shifted `L`-cylinder observable on `ℤ_[p]`, reading base-`p` digits `n, ..., n+L-1`. -/
noncomputable def padicShiftedObs (p n L : ℕ) [Fact p.Prime] (g : ZMod (p ^ L) → ℂ) (x : ℤ_[p]) : ℂ :=
  UltrametricDEL.shiftedObs p n L g (PadicInt.toZModPow (p := p) (n + L) x)

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (z : ZMod N) :
    ‖ZMod.stdAddChar (N := N) z‖ = 1 := by
  have hz : z = ((z.val : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hz, ZMod.stdAddChar_coe]
  have hrew :
      2 * (Real.pi : ℂ) * Complex.I * ((z.val : ℤ) : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (z.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private lemma star_stdAddChar {N : ℕ} [NeZero N] (z : ZMod N) :
    star (ZMod.stdAddChar (N := N) z) = ZMod.stdAddChar (N := N) (-z) := by
  have hz : z = ((z.val : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hnz : -z = ((-(z.val : ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hz]
  conv_rhs => rw [hnz]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

theorem norm_padicChar (p : ℕ) [Fact p.Prime] (M : ℕ) (ξ : ZMod (p ^ M)) (x : ℤ_[p]) :
    ‖padicChar p M ξ x‖ = 1 :=
  norm_stdAddChar (ξ * PadicInt.toZModPow (p := p) M x)

theorem continuous_padicChar (p : ℕ) [Fact p.Prime] (M : ℕ) (ξ : ZMod (p ^ M)) :
    Continuous (padicChar p M ξ) := by
  change Continuous ((fun z : ZMod (p ^ M) => ZMod.stdAddChar (N := p ^ M) (ξ * z)) ∘
    (PadicInt.toZModPow (p := p) M))
  exact continuous_of_discreteTopology.comp (continuous_toZModPow p M)

theorem measurable_padicChar (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (M : ℕ) (ξ : ZMod (p ^ M)) :
    Measurable (padicChar p M ξ) :=
  (continuous_padicChar p M ξ).measurable

theorem continuous_padicShiftedObs (p n L : ℕ) [Fact p.Prime] (g : ZMod (p ^ L) → ℂ) :
    Continuous (padicShiftedObs p n L g) :=
  continuous_of_discreteTopology.comp (continuous_toZModPow p (n + L))

theorem measurable_padicShiftedObs (p n L : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (g : ZMod (p ^ L) → ℂ) :
    Measurable (padicShiftedObs p n L g) :=
  (continuous_padicShiftedObs p n L g).measurable

private lemma norm_padicShiftedObs_le (p n L : ℕ) [Fact p.Prime] (g : ZMod (p ^ L) → ℂ)
    (x : ℤ_[p]) :
    ‖padicShiftedObs p n L g x‖ ≤ ∑ y : ZMod (p ^ L), ‖g y‖ :=
  Finset.single_le_sum (fun y _ => norm_nonneg (g y)) (Finset.mem_univ _)

private lemma integrable_padicChar (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [MeasureTheory.IsProbabilityMeasure μ]
    (M : ℕ) (ξ : ZMod (p ^ M)) :
    Integrable (padicChar p M ξ) μ :=
  Integrable.of_bound (measurable_padicChar p M ξ).aestronglyMeasurable 1
    (ae_of_all μ fun x => by rw [norm_padicChar])

private lemma integrable_padicShiftedObs (p n L : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [MeasureTheory.IsProbabilityMeasure μ]
    (g : ZMod (p ^ L) → ℂ) :
    Integrable (padicShiftedObs p n L g) μ :=
  Integrable.of_bound (measurable_padicShiftedObs p n L g).aestronglyMeasurable
    (∑ y : ZMod (p ^ L), ‖g y‖)
    (ae_of_all μ fun x => norm_padicShiftedObs_le p n L g x)

private lemma integrable_padicShiftedObs_mul_star (p m n L : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [MeasureTheory.IsProbabilityMeasure μ]
    (g : ZMod (p ^ L) → ℂ) :
    Integrable (fun x => padicShiftedObs p m L g x * star (padicShiftedObs p n L g x)) μ := by
  have hmeas : Measurable (fun x => padicShiftedObs p m L g x * star (padicShiftedObs p n L g x)) :=
    (measurable_padicShiftedObs p m L g).mul
      (continuous_star.measurable.comp (measurable_padicShiftedObs p n L g))
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((∑ y : ZMod (p ^ L), ‖g y‖) ^ 2)
    (ae_of_all μ fun x => ?_)
  rw [norm_mul, norm_star, sq]
  exact mul_le_mul (norm_padicShiftedObs_le p m L g x) (norm_padicShiftedObs_le p n L g x)
    (norm_nonneg _) (Finset.sum_nonneg fun y _ => norm_nonneg (g y))

/-- Lifting a frequency `ξ : ZMod (p ^ M₁)` to `ZMod (p ^ M₂)` for `M₁ ≤ M₂` preserves both
the character `padicChar` everywhere on `ℤ_[p]` and the rational dual frequency `dualFreq`
in `ℚ_[p]`. -/
theorem padicChar_lift (p : ℕ) [Fact p.Prime] {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (ξ : ZMod (p ^ M₁)) :
    (∀ x : ℤ_[p],
      padicChar p M₁ ξ x =
        padicChar p M₂ ((p ^ (M₂ - M₁) * ξ.val : ℕ) : ZMod (p ^ M₂)) x) ∧
    dualFreq p M₁ ξ =
      dualFreq p M₂ ((p ^ (M₂ - M₁) * ξ.val : ℕ) : ZMod (p ^ M₂)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpow : p ^ M₂ = p ^ (M₂ - M₁) * p ^ M₁ := by
    rw [← pow_add, Nat.sub_add_cancel hM]
  constructor
  · intro x
    set a : ℕ := (PadicInt.toZModPow (p := p) M₂ x).val
    have ha₂ : PadicInt.toZModPow (p := p) M₂ x = (a : ZMod (p ^ M₂)) :=
      (ZMod.natCast_zmod_val _).symm
    have ha₁ : PadicInt.toZModPow (p := p) M₁ x = (a : ZMod (p ^ M₁)) := by
      rw [← PadicInt.cast_toZModPow M₁ M₂ hM x, ha₂, ZMod.cast_natCast (pow_dvd_pow p hM)]
    simp only [padicChar, ha₁, ha₂]
    have harg₁ : ξ * (a : ZMod (p ^ M₁)) = (((ξ.val * a : ℕ) : ℤ) : ZMod (p ^ M₁)) := by
      rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    have harg₂ :
        ((p ^ (M₂ - M₁) * ξ.val : ℕ) : ZMod (p ^ M₂)) * (a : ZMod (p ^ M₂)) =
          (((p ^ (M₂ - M₁) * ξ.val * a : ℕ) : ℤ) : ZMod (p ^ M₂)) := by
      push_cast
      rfl
    rw [harg₁, harg₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    have hpow_c : ((p ^ M₂ : ℕ) : ℂ) = ((p ^ (M₂ - M₁) : ℕ) : ℂ) * ((p ^ M₁ : ℕ) : ℂ) := by
      exact_mod_cast hpow
    have hne_c : ((p ^ (M₂ - M₁) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ hp_ne)
    rw [hpow_c]
    push_cast at hne_c ⊢
    field_simp [hne_c]
  · simp only [dualFreq]
    have hlt : p ^ (M₂ - M₁) * ξ.val < p ^ M₂ := by
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_left ξ.val_lt (pow_pos hp_pos _)
    rw [ZMod.val_natCast_of_lt hlt]
    have hpow_q : (p : ℚ_[p]) ^ M₂ = (p : ℚ_[p]) ^ (M₂ - M₁) * (p : ℚ_[p]) ^ M₁ := by
      rw [← pow_add, Nat.sub_add_cancel hM]
    have hp_q_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
    have hpow_q_ne : (p : ℚ_[p]) ^ (M₂ - M₁) ≠ 0 := pow_ne_zero _ hp_q_ne
    rw [Nat.cast_mul, Nat.cast_pow, hpow_q, mul_div_mul_left _ _ hpow_q_ne]

/-- Product of a $p$-adic character and the complex conjugate of another at the same level. -/
theorem padicChar_mul_conj (p : ℕ) [Fact p.Prime] (M : ℕ) (ξ₁ ξ₂ : ZMod (p ^ M)) (x : ℤ_[p]) :
    padicChar p M ξ₁ x * star (padicChar p M ξ₂ x) = padicChar p M (ξ₁ - ξ₂) x := by
  simp only [padicChar, star_stdAddChar, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Upper and spectral-gap lower norm bounds for `dualFreq p (n + L) ξ` in `ℚ_[p]`. -/
theorem dualFreq_norm_bounds (p n L : ℕ) [Fact p.Prime] (_hL : 1 ≤ L)
    (ξ : ZMod (p ^ (n + L))) :
    ‖dualFreq p (n + L) ξ‖ ≤ (p : ℝ) ^ (n + L) ∧
      (¬ (p ^ L ∣ ξ.val) → (p : ℝ) ^ (n + 1) ≤ ‖dualFreq p (n + L) ξ‖) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hnorm_eq : ‖dualFreq p (n + L) ξ‖ = ‖(ξ.val : ℚ_[p])‖ * (p : ℝ) ^ (n + L) := by
    simp only [dualFreq, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  constructor
  · rw [hnorm_eq]
    have h1 : ‖(ξ.val : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (p := p) (ξ.val : ℤ)
    calc
      ‖(ξ.val : ℚ_[p])‖ * (p : ℝ) ^ (n + L) ≤ 1 * (p : ℝ) ^ (n + L) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (p : ℝ) ^ (n + L) := one_mul _
  · intro hndvd
    rw [hnorm_eq]
    have hndvd_int : ¬ ((p ^ L : ℤ) ∣ (ξ.val : ℤ)) := by
      intro h
      apply hndvd
      exact Int.natCast_dvd_natCast.mp (by simpa using h)
    have hnot_le : ¬ (‖((ξ.val : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(L : ℤ))) :=
      mt (Padic.norm_int_le_pow_iff_dvd (p := p) (ξ.val : ℤ) L).mp hndvd_int
    rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one, not_lt, Int.cast_natCast] at hnot_le
    calc
      (p : ℝ) ^ (n + 1)
        = (p : ℝ) ^ ((-(L : ℤ) + 1) + ((n + L : ℕ) : ℤ)) := by
          rw [← zpow_natCast]
          congr 1
          omega
      _ = (p : ℝ) ^ (-(L : ℤ) + 1) * (p : ℝ) ^ ((n + L : ℕ) : ℤ) :=
          zpow_add₀ hp_pos.ne' _ _
      _ = (p : ℝ) ^ (-(L : ℤ) + 1) * (p : ℝ) ^ (n + L) := by
          rw [zpow_natCast]
      _ ≤ ‖(ξ.val : ℚ_[p])‖ * (p : ℝ) ^ (n + L) :=
          mul_le_mul_of_nonneg_right hnot_le (by positivity)

/-- Exact finite Fourier inversion formula for `padicShiftedObs` on `ℤ_[p]`. -/
theorem padicShiftedObs_fourier_expansion (p n L : ℕ) [Fact p.Prime]
    (g : ZMod (p ^ L) → ℂ) (x : ℤ_[p]) :
    padicShiftedObs p n L g x =
      ((p ^ (n + L) : ℂ)⁻¹) *
        ∑ ξ : ZMod (p ^ (n + L)),
          ZMod.dft (UltrametricDEL.shiftedObs p n L g) ξ * padicChar p (n + L) ξ x := by
  set y : ZMod (p ^ (n + L)) := PadicInt.toZModPow (p := p) (n + L) x
  set f : ZMod (p ^ (n + L)) → ℂ := UltrametricDEL.shiftedObs p n L g
  have hinv := congr_fun (ZMod.dft.symm_apply_apply f) y
  rw [ZMod.invDFT_apply] at hinv
  change f y = _
  rw [← hinv, smul_eq_mul, Nat.cast_pow]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [smul_eq_mul, mul_comm, padicChar]

/-! ### Section 3: Correlation Decay & $O(1/N)$ $L^2$-Variance Bound on `ℤ_[p]` -/

/-- Power-law $p$-adic Fourier decay of a measure `μ` on `ℤ_[p]`. -/
def HasPowerLawPadicFourierDecay (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) (C δ : ℝ) : Prop :=
  0 ≤ C ∧ 0 < δ ∧
    ∀ (M : ℕ) (ξ : ZMod (p ^ M)), ξ ≠ 0 →
      ‖padicFourier p μ M ξ‖ ≤ C * ‖dualFreq p M ξ‖ ^ (-δ)

private lemma dualFreq_sub_eq_add_int (p : ℕ) [Fact p.Prime] (M : ℕ) (a b : ZMod (p ^ M)) :
    ∃ k : ℤ, dualFreq p M (a - b) = (dualFreq p M a + (k : ℚ_[p])) - dualFreq p M b := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpow_ne : (p : ℚ_[p]) ^ M ≠ 0 := pow_ne_zero M hp_ne
  have hzero : (((((a - b).val : ℤ) - ((a.val : ℤ) - (b.val : ℤ))) : ℤ) : ZMod (p ^ M)) = 0 := by
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  have hdvd : ((p ^ M : ℕ) : ℤ) ∣ (((a - b).val : ℤ) - ((a.val : ℤ) - (b.val : ℤ))) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hk' : (((a - b).val : ℤ) : ℚ_[p]) =
      ((a.val : ℤ) : ℚ_[p]) - ((b.val : ℤ) : ℚ_[p]) + ((p ^ M : ℕ) : ℚ_[p]) * (k : ℚ_[p]) := by
    have hcast := congrArg (Int.cast : ℤ → ℚ_[p]) hk
    push_cast at hcast ⊢
    linear_combination hcast
  simp only [dualFreq]
  have h1 : ((a - b).val : ℚ_[p]) =
      (a.val : ℚ_[p]) - (b.val : ℚ_[p]) + (p : ℚ_[p]) ^ M * (k : ℚ_[p]) := by
    simpa [Int.cast_natCast, Nat.cast_pow] using hk'
  rw [h1]
  field_simp [hpow_ne]
  ring

private lemma dualFreq_diff_separated (p : ℕ) [Fact p.Prime] {n n' L : ℕ} (hsep : n + L ≤ n')
    {a b : ZMod (p ^ (n' + L))}
    (ha : ‖dualFreq p (n' + L) a‖ ≤ (p : ℝ) ^ (n + L))
    (hb : (p : ℝ) ^ (n' + 1) ≤ ‖dualFreq p (n' + L) b‖) :
    a - b ≠ 0 ∧ (p : ℝ) ^ (n' + 1) ≤ ‖dualFreq p (n' + L) (a - b)‖ := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases dualFreq_sub_eq_add_int p (n' + L) a b with ⟨k, hk⟩
  set η₁ : ℚ_[p] := dualFreq p (n' + L) a + (k : ℚ_[p])
  set η₂ : ℚ_[p] := dualFreq p (n' + L) b
  have hη₁ : ‖η₁‖ ≤ (p : ℝ) ^ (n + L) := by
    have hk_le : ‖(k : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one k
    have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ (n + L) := one_le_pow₀ hp_gt1.le
    calc
      ‖η₁‖ ≤ max ‖dualFreq p (n' + L) a‖ ‖(k : ℚ_[p])‖ := Padic.nonarchimedean _ _
      _ ≤ (p : ℝ) ^ (n + L) := max_le ha (le_trans hk_le h1_le)
  have hsep_res := UltrametricDEL.ultrametric_frequency_separation hp_gt1 hsep hη₁ hb
  have hnorm_sub : ‖dualFreq p (n' + L) (a - b)‖ = ‖η₂ - η₁‖ := by
    rw [hk, norm_sub_rev]
  have hlb : (p : ℝ) ^ (n' + 1) ≤ ‖dualFreq p (n' + L) (a - b)‖ := by
    rw [hnorm_sub]
    exact hsep_res.2
  have hne : a - b ≠ 0 := by
    intro h0
    have hzero : ‖dualFreq p (n' + L) (a - b)‖ = 0 := by
      simp [h0, dualFreq]
    have hpos : (0 : ℝ) < (p : ℝ) ^ (n' + 1) := by positivity
    linarith
  exact ⟨hne, hlb⟩

/-- Off-diagonal correlation decay for shifted mean-zero cylinder observables under power-law
$p$-adic Fourier decay. -/
theorem padic_correlation_decay (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [MeasureTheory.IsProbabilityMeasure μ]
    {C δ : ℝ} (hdec : HasPowerLawPadicFourierDecay p μ C δ)
    {n n' L : ℕ} (hL : 1 ≤ L) (hsep : n + L ≤ n')
    (g : ZMod (p ^ L) → ℂ) (hg : ∑ y : ZMod (p ^ L), g y = 0) :
    ‖∫ x : ℤ_[p], padicShiftedObs p n L g x * star (padicShiftedObs p n' L g x) ∂μ‖ ≤
      (C * ((1 / (p ^ L : ℝ)) * ∑ η : ZMod (p ^ L), ‖ZMod.dft g η‖) ^ 2 *
        (3 + Real.log (p : ℝ)) ^ 2) *
        (n + 1 : ℝ) * (n' + 1 : ℝ) * ((p : ℝ) ^ (-δ)) ^ n' := by
  rcases hdec with ⟨hC, hδ, hdecay⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hMle : n + L ≤ n' + L := by omega
  set c₁ : ZMod (p ^ (n + L)) → ℂ := ZMod.dft (UltrametricDEL.shiftedObs p n L g)
  set c₂ : ZMod (p ^ (n' + L)) → ℂ := ZMod.dft (UltrametricDEL.shiftedObs p n' L g)
  set lift : ZMod (p ^ (n + L)) → ZMod (p ^ (n' + L)) :=
    fun ξ₁ => ((p ^ ((n' + L) - (n + L)) * ξ₁.val : ℕ) : ZMod (p ^ (n' + L)))
  -- Step 1: Express the integrand as a finite linear combination of characters
  have hpt : ∀ x : ℤ_[p],
      padicShiftedObs p n L g x * star (padicShiftedObs p n' L g x) =
        ((p ^ (n + L) : ℂ)⁻¹ * (p ^ (n' + L) : ℂ)⁻¹) *
          ∑ ξ₁ : ZMod (p ^ (n + L)), ∑ ξ₂ : ZMod (p ^ (n' + L)),
            (c₁ ξ₁ * star (c₂ ξ₂)) * padicChar p (n' + L) (lift ξ₁ - ξ₂) x := by
    intro x
    rw [padicShiftedObs_fourier_expansion p n L g x,
      padicShiftedObs_fourier_expansion p n' L g x]
    change (((p ^ (n + L) : ℂ)⁻¹) * ∑ ξ₁ : ZMod (p ^ (n + L)), c₁ ξ₁ * padicChar p (n + L) ξ₁ x) *
        star (((p ^ (n' + L) : ℂ)⁻¹) *
          ∑ ξ₂ : ZMod (p ^ (n' + L)), c₂ ξ₂ * padicChar p (n' + L) ξ₂ x) = _
    have hstar_inv : star ((p ^ (n' + L) : ℂ)⁻¹) = (p ^ (n' + L) : ℂ)⁻¹ := by
      simp
    rw [star_mul', hstar_inv, star_sum]
    have hmul :
        (((p ^ (n + L) : ℂ)⁻¹) * ∑ ξ₁ : ZMod (p ^ (n + L)), c₁ ξ₁ * padicChar p (n + L) ξ₁ x) *
          (((p ^ (n' + L) : ℂ)⁻¹) *
            ∑ ξ₂ : ZMod (p ^ (n' + L)), star (c₂ ξ₂ * padicChar p (n' + L) ξ₂ x)) =
          ((p ^ (n + L) : ℂ)⁻¹ * (p ^ (n' + L) : ℂ)⁻¹) *
            ((∑ ξ₁ : ZMod (p ^ (n + L)), c₁ ξ₁ * padicChar p (n + L) ξ₁ x) *
              (∑ ξ₂ : ZMod (p ^ (n' + L)), star (c₂ ξ₂ * padicChar p (n' + L) ξ₂ x))) := by
      ring
    rw [hmul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ₂ _ => ?_
    rw [star_mul', (padicChar_lift p hMle ξ₁).1 x, ← padicChar_mul_conj p (n' + L) (lift ξ₁) ξ₂ x]
    ring
  -- Step 2: Integrate term-by-term
  have hint_eq :
      ∫ x : ℤ_[p], padicShiftedObs p n L g x * star (padicShiftedObs p n' L g x) ∂μ =
        ((p ^ (n + L) : ℂ)⁻¹ * (p ^ (n' + L) : ℂ)⁻¹) *
          ∑ ξ₁ : ZMod (p ^ (n + L)), ∑ ξ₂ : ZMod (p ^ (n' + L)),
            (c₁ ξ₁ * star (c₂ ξ₂)) * padicFourier p μ (n' + L) (lift ξ₁ - ξ₂) := by
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun ξ₁ _ => ?_
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun ξ₂ _ => ?_
        rw [MeasureTheory.integral_const_mul]
        rfl
      · intro ξ₂ _
        exact (integrable_padicChar p μ (n' + L) (lift ξ₁ - ξ₂)).const_mul _
    · intro ξ₁ _
      exact integrable_finsetSum _ fun ξ₂ _ =>
        (integrable_padicChar p μ (n' + L) (lift ξ₁ - ξ₂)).const_mul _
  -- Step 3: Bound each frequency pair (ξ₁, ξ₂)
  have hterm : ∀ (ξ₁ : ZMod (p ^ (n + L))) (ξ₂ : ZMod (p ^ (n' + L))),
      ‖(c₁ ξ₁ * star (c₂ ξ₂)) * padicFourier p μ (n' + L) (lift ξ₁ - ξ₂)‖ ≤
        (‖c₁ ξ₁‖ * ‖c₂ ξ₂‖) * (C * ((p : ℝ) ^ (-δ)) ^ n') := by
    intro ξ₁ ξ₂
    rw [norm_mul, norm_mul, norm_star]
    by_cases hdiv : p ^ L ∣ ξ₂.val
    · have hc2 : c₂ ξ₂ = 0 :=
        UltrametricDEL.dft_shiftedObs_spectral_gap p n' L g hg ξ₂ hdiv
      simp [hc2]
    · have h1_norm : ‖dualFreq p (n' + L) (lift ξ₁)‖ ≤ (p : ℝ) ^ (n + L) := by
        rw [← (padicChar_lift p hMle ξ₁).2]
        exact (dualFreq_norm_bounds p n L hL ξ₁).1
      have h2_norm : (p : ℝ) ^ (n' + 1) ≤ ‖dualFreq p (n' + L) ξ₂‖ :=
        (dualFreq_norm_bounds p n' L hL ξ₂).2 hdiv
      have hdiff := dualFreq_diff_separated p hsep h1_norm h2_norm
      have hfourier := hdecay (n' + L) (lift ξ₁ - ξ₂) hdiff.1
      have hpow_le : (p : ℝ) ^ n' ≤ ‖dualFreq p (n' + L) (lift ξ₁ - ξ₂)‖ :=
        le_trans (pow_le_pow_right₀ hp_ge1 (Nat.le_succ n')) hdiff.2
      have hrpow_le : ‖dualFreq p (n' + L) (lift ξ₁ - ξ₂)‖ ^ (-δ) ≤ ((p : ℝ) ^ (-δ)) ^ n' := by
        calc
          ‖dualFreq p (n' + L) (lift ξ₁ - ξ₂)‖ ^ (-δ)
            ≤ ((p : ℝ) ^ n') ^ (-δ) :=
              Real.rpow_le_rpow_of_nonpos (pow_pos hp_pos n') hpow_le (by linarith)
          _ = ((p : ℝ) ^ (n' : ℝ)) ^ (-δ) := by rw [Real.rpow_natCast]
          _ = (p : ℝ) ^ ((n' : ℝ) * (-δ)) := (Real.rpow_mul hp_pos.le _ _).symm
          _ = (p : ℝ) ^ ((-δ) * (n' : ℝ)) := by ring_nf
          _ = ((p : ℝ) ^ (-δ)) ^ (n' : ℝ) := Real.rpow_mul hp_pos.le _ _
          _ = ((p : ℝ) ^ (-δ)) ^ n' := Real.rpow_natCast _ _
      have hfb : ‖padicFourier p μ (n' + L) (lift ξ₁ - ξ₂)‖ ≤ C * ((p : ℝ) ^ (-δ)) ^ n' :=
        le_trans hfourier (mul_le_mul_of_nonneg_left hrpow_le hC)
      exact mul_le_mul_of_nonneg_left hfb (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Step 4: Combine triangle inequality with the UltrametricDEL Fourier ℓ¹ bound
  have hnorm_le :
      ‖∫ x : ℤ_[p], padicShiftedObs p n L g x * star (padicShiftedObs p n' L g x) ∂μ‖ ≤
        ((1 / (p ^ (n + L) : ℝ)) * ∑ ξ₁ : ZMod (p ^ (n + L)), ‖c₁ ξ₁‖) *
          ((1 / (p ^ (n' + L) : ℝ)) * ∑ ξ₂ : ZMod (p ^ (n' + L)), ‖c₂ ξ₂‖) *
          (C * ((p : ℝ) ^ (-δ)) ^ n') := by
    rw [hint_eq, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_pow,
      Complex.norm_natCast]
    have hsum_bound :
        ‖∑ ξ₁ : ZMod (p ^ (n + L)), ∑ ξ₂ : ZMod (p ^ (n' + L)),
            (c₁ ξ₁ * star (c₂ ξ₂)) * padicFourier p μ (n' + L) (lift ξ₁ - ξ₂)‖ ≤
          (∑ ξ₁ : ZMod (p ^ (n + L)), ‖c₁ ξ₁‖) *
            (∑ ξ₂ : ZMod (p ^ (n' + L)), ‖c₂ ξ₂‖) *
            (C * ((p : ℝ) ^ (-δ)) ^ n') := by
      calc
        ‖∑ ξ₁ : ZMod (p ^ (n + L)), ∑ ξ₂ : ZMod (p ^ (n' + L)),
            (c₁ ξ₁ * star (c₂ ξ₂)) * padicFourier p μ (n' + L) (lift ξ₁ - ξ₂)‖
          ≤ ∑ ξ₁ : ZMod (p ^ (n + L)),
              ‖∑ ξ₂ : ZMod (p ^ (n' + L)),
                (c₁ ξ₁ * star (c₂ ξ₂)) * padicFourier p μ (n' + L) (lift ξ₁ - ξ₂)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ξ₁ : ZMod (p ^ (n + L)), ∑ ξ₂ : ZMod (p ^ (n' + L)),
              ‖(c₁ ξ₁ * star (c₂ ξ₂)) * padicFourier p μ (n' + L) (lift ξ₁ - ξ₂)‖ :=
            Finset.sum_le_sum fun ξ₁ _ => norm_sum_le _ _
        _ ≤ ∑ ξ₁ : ZMod (p ^ (n + L)), ∑ ξ₂ : ZMod (p ^ (n' + L)),
              (‖c₁ ξ₁‖ * ‖c₂ ξ₂‖) * (C * ((p : ℝ) ^ (-δ)) ^ n') :=
            Finset.sum_le_sum fun ξ₁ _ => Finset.sum_le_sum fun ξ₂ _ => hterm ξ₁ ξ₂
        _ = (∑ ξ₁ : ZMod (p ^ (n + L)), ‖c₁ ξ₁‖) *
              (∑ ξ₂ : ZMod (p ^ (n' + L)), ‖c₂ ξ₂‖) *
              (C * ((p : ℝ) ^ (-δ)) ^ n') := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
    calc
      ((p : ℝ) ^ (n + L))⁻¹ * ((p : ℝ) ^ (n' + L))⁻¹ *
          ‖∑ ξ₁ : ZMod (p ^ (n + L)), ∑ ξ₂ : ZMod (p ^ (n' + L)),
            (c₁ ξ₁ * star (c₂ ξ₂)) * padicFourier p μ (n' + L) (lift ξ₁ - ξ₂)‖
        ≤ ((p : ℝ) ^ (n + L))⁻¹ * ((p : ℝ) ^ (n' + L))⁻¹ *
            ((∑ ξ₁ : ZMod (p ^ (n + L)), ‖c₁ ξ₁‖) *
              (∑ ξ₂ : ZMod (p ^ (n' + L)), ‖c₂ ξ₂‖) *
              (C * ((p : ℝ) ^ (-δ)) ^ n')) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = ((1 / (p ^ (n + L) : ℝ)) * ∑ ξ₁ : ZMod (p ^ (n + L)), ‖c₁ ξ₁‖) *
            ((1 / (p ^ (n' + L) : ℝ)) * ∑ ξ₂ : ZMod (p ^ (n' + L)), ‖c₂ ξ₂‖) *
            (C * ((p : ℝ) ^ (-δ)) ^ n') := by
          ring
  -- Step 5: Apply UltrametricDEL.shiftedObs_fourier_l1_bound to both factors
  set A : ℝ := (1 / (p ^ L : ℝ)) * ∑ η : ZMod (p ^ L), ‖ZMod.dft g η‖
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hl1_1 :
      (1 / (p ^ (n + L) : ℝ)) * ∑ ξ₁ : ZMod (p ^ (n + L)), ‖c₁ ξ₁‖ ≤
        A * ((3 + Real.log (p : ℝ)) * (n + 1 : ℝ)) := by
    refine le_trans (UltrametricDEL.shiftedObs_fourier_l1_bound p n L hp2 hL g hg) ?_
    refine mul_le_mul_of_nonneg_left ?_ hA_nonneg
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hl1_2 :
      (1 / (p ^ (n' + L) : ℝ)) * ∑ ξ₂ : ZMod (p ^ (n' + L)), ‖c₂ ξ₂‖ ≤
        A * ((3 + Real.log (p : ℝ)) * (n' + 1 : ℝ)) := by
    refine le_trans (UltrametricDEL.shiftedObs_fourier_l1_bound p n' L hp2 hL g hg) ?_
    refine mul_le_mul_of_nonneg_left ?_ hA_nonneg
    have hn'_nonneg : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg n'
    nlinarith
  have hf1_nonneg : 0 ≤ (1 / (p ^ (n + L) : ℝ)) * ∑ ξ₁ : ZMod (p ^ (n + L)), ‖c₁ ξ₁‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hf2_nonneg : 0 ≤ (1 / (p ^ (n' + L) : ℝ)) * ∑ ξ₂ : ZMod (p ^ (n' + L)), ‖c₂ ξ₂‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hprod_le :
      ((1 / (p ^ (n + L) : ℝ)) * ∑ ξ₁ : ZMod (p ^ (n + L)), ‖c₁ ξ₁‖) *
        ((1 / (p ^ (n' + L) : ℝ)) * ∑ ξ₂ : ZMod (p ^ (n' + L)), ‖c₂ ξ₂‖) ≤
      (A * ((3 + Real.log (p : ℝ)) * (n + 1 : ℝ))) *
        (A * ((3 + Real.log (p : ℝ)) * (n' + 1 : ℝ))) :=
    mul_le_mul hl1_1 hl1_2 hf2_nonneg (by positivity)
  have hCpow_nonneg : 0 ≤ C * ((p : ℝ) ^ (-δ)) ^ n' := by
    have : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg hp_pos.le (-δ)
    positivity
  calc
    ‖∫ x : ℤ_[p], padicShiftedObs p n L g x * star (padicShiftedObs p n' L g x) ∂μ‖
      ≤ ((1 / (p ^ (n + L) : ℝ)) * ∑ ξ₁ : ZMod (p ^ (n + L)), ‖c₁ ξ₁‖) *
          ((1 / (p ^ (n' + L) : ℝ)) * ∑ ξ₂ : ZMod (p ^ (n' + L)), ‖c₂ ξ₂‖) *
          (C * ((p : ℝ) ^ (-δ)) ^ n') := hnorm_le
    _ ≤ ((A * ((3 + Real.log (p : ℝ)) * (n + 1 : ℝ))) *
          (A * ((3 + Real.log (p : ℝ)) * (n' + 1 : ℝ)))) *
          (C * ((p : ℝ) ^ (-δ)) ^ n') :=
        mul_le_mul_of_nonneg_right hprod_le hCpow_nonneg
    _ = (C * A ^ 2 * (3 + Real.log (p : ℝ)) ^ 2) *
          (n + 1 : ℝ) * (n' + 1 : ℝ) * ((p : ℝ) ^ (-δ)) ^ n' := by
        ring

private lemma complex_norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- $O(1/N)$ $L^2$-variance bound for Birkhoff averages of shifted mean-zero cylinder
observables on `ℤ_[p]`, derived directly via `UltrametricDEL.del_variance_O_inv_N`. -/
theorem padic_birkhoff_L2_variance_bound (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [MeasureTheory.IsProbabilityMeasure μ]
    {C δ : ℝ} (hdec : HasPowerLawPadicFourierDecay p μ C δ)
    {L : ℕ} (hL : 1 ≤ L)
    (g : ZMod (p ^ L) → ℂ) (hg : ∑ y : ZMod (p ^ L), g y = 0) :
    ∃ K_const : ℝ, 0 ≤ K_const ∧
      ∀ N : ℕ, 1 ≤ N →
        ∫ x : ℤ_[p],
          ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, padicShiftedObs p n L g x‖ ^ 2 ∂μ ≤
          K_const / (N : ℝ) := by
  rcases hdec with ⟨hC, hδ, hdecay⟩
  have hdec' : HasPowerLawPadicFourierDecay p μ C δ := ⟨hC, hδ, hdecay⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set C_mat : ℕ → ℕ → ℝ :=
    fun m n => (∫ x : ℤ_[p], padicShiftedObs p m L g x * star (padicShiftedObs p n L g x) ∂μ).re
  set M_g : ℝ := ∑ y : ZMod (p ^ L), ‖g y‖
  have hMg_nonneg : 0 ≤ M_g := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set K_corr : ℝ :=
    C * ((1 / (p ^ L : ℝ)) * ∑ η : ZMod (p ^ L), ‖ZMod.dft g η‖) ^ 2 *
      (3 + Real.log (p : ℝ)) ^ 2
  set B : ℝ := max (M_g ^ 2) K_corr
  have hB : 0 ≤ B := le_trans (sq_nonneg M_g) (le_max_left _ _)
  have hC_re : ∀ m n,
      C_mat m n =
        ∫ x : ℤ_[p], (padicShiftedObs p m L g x * star (padicShiftedObs p n L g x)).re ∂μ := by
    intro m n
    exact (Complex.reCLM.integral_comp_comm
      (integrable_padicShiftedObs_mul_star p m n L μ g)).symm
  have hC_symm : ∀ m n, C_mat m n = C_mat n m := by
    intro m n
    rw [hC_re m n, hC_re n m]
    refine MeasureTheory.integral_congr_ae (ae_of_all μ fun x => ?_)
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hdiag : ∀ m n, |C_mat m n| ≤ B := by
    intro m n
    refine le_trans ?_ (le_max_left (M_g ^ 2) K_corr)
    calc
      |C_mat m n|
        ≤ ‖∫ x : ℤ_[p], padicShiftedObs p m L g x * star (padicShiftedObs p n L g x) ∂μ‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∫ x : ℤ_[p], ‖padicShiftedObs p m L g x * star (padicShiftedObs p n L g x)‖ ∂μ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _x : ℤ_[p], M_g ^ 2 ∂μ := by
          refine MeasureTheory.integral_mono_of_nonneg
            (ae_of_all μ fun x => norm_nonneg _) (integrable_const _)
            (ae_of_all μ fun x => ?_)
          dsimp only
          rw [norm_mul, norm_star, sq]
          exact mul_le_mul (norm_padicShiftedObs_le p m L g x)
            (norm_padicShiftedObs_le p n L g x) (norm_nonneg _) hMg_nonneg
      _ = M_g ^ 2 := by
          rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hr0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg hp_pos.le (-δ)
  have hr1 : (p : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have hoff_upper : ∀ m n, m + L ≤ n →
      |C_mat m n| ≤ B * ((m + 1 : ℝ) ^ 1 * (n + 1 : ℝ) ^ 1 * ((p : ℝ) ^ (-δ)) ^ n) := by
    intro m n hmn
    have hcorr := padic_correlation_decay p μ hdec' hL hmn g hg
    have hle := le_trans (Complex.abs_re_le_norm _) hcorr
    have hnonneg : 0 ≤ (m + 1 : ℝ) * (n + 1 : ℝ) * ((p : ℝ) ^ (-δ)) ^ n := by positivity
    calc
      |C_mat m n|
        ≤ K_corr * (m + 1 : ℝ) * (n + 1 : ℝ) * ((p : ℝ) ^ (-δ)) ^ n := hle
      _ = K_corr * ((m + 1 : ℝ) * (n + 1 : ℝ) * ((p : ℝ) ^ (-δ)) ^ n) := by ring
      _ ≤ B * ((m + 1 : ℝ) * (n + 1 : ℝ) * ((p : ℝ) ^ (-δ)) ^ n) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg
      _ = B * ((m + 1 : ℝ) ^ 1 * (n + 1 : ℝ) ^ 1 * ((p : ℝ) ^ (-δ)) ^ n) := by ring
  have hoff_lower : ∀ m n, n + L ≤ m →
      |C_mat m n| ≤ B * ((m + 1 : ℝ) ^ 1 * (n + 1 : ℝ) ^ 1 * ((p : ℝ) ^ (-δ)) ^ m) := by
    intro m n hnm
    rw [hC_symm m n]
    have hup := hoff_upper n m hnm
    linarith [show B * ((n + 1 : ℝ) ^ 1 * (m + 1 : ℝ) ^ 1 * ((p : ℝ) ^ (-δ)) ^ m) =
        B * ((m + 1 : ℝ) ^ 1 * (n + 1 : ℝ) ^ 1 * ((p : ℝ) ^ (-δ)) ^ m) by ring]
  obtain ⟨K_const, hK_nonneg, hdel⟩ :=
    UltrametricDEL.del_variance_O_inv_N C_mat B hB L 1 ((p : ℝ) ^ (-δ)) hr0 hr1
      hdiag hoff_upper hoff_lower
  refine ⟨K_const, hK_nonneg, fun N hN => ?_⟩
  -- Expand the L² norm squared of the Birkhoff average into the correlation matrix
  have hexpand : ∀ x : ℤ_[p],
      ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, padicShiftedObs p n L g x‖ ^ 2 =
        (1 / (N : ℝ) ^ 2) *
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (padicShiftedObs p m L g x * star (padicShiftedObs p n L g x)).re := by
    intro x
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow,
      complex_norm_sq_eq_re_mul_star, star_sum, Finset.sum_mul, Complex.re_sum, one_div]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
  have hint_expand :
      ∫ x : ℤ_[p], ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, padicShiftedObs p n L g x‖ ^ 2 ∂μ =
        (1 / (N : ℝ) ^ 2) *
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, C_mat m n := by
    simp_rw [hexpand]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => (hC_re m n).symm
      · intro n _
        exact Complex.reCLM.integrable_comp (integrable_padicShiftedObs_mul_star p m n L μ g)
    · intro m _
      exact integrable_finsetSum _ fun n _ =>
        Complex.reCLM.integrable_comp (integrable_padicShiftedObs_mul_star p m n L μ g)
  rw [hint_expand]
  refine le_trans ?_ (hdel N hN)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => le_abs_self _

/-! ### Section 4: End-to-End Theorem 1.6(a): $\mu$-a.e. Base-$p$ Normality on `ℤ_[p]` -/

/-- Deterministic bridging lemma: if the Birkhoff averages of a uniformly bounded sequence
converge to `0` along squares `k ↦ k ^ 2`, then they converge to `0` along all `N`. -/
private lemma birkhoff_tendsto_zero_of_sq_tendsto_zero {f : ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hsq : Filter.Tendsto
      (fun k : ℕ => ((k ^ 2 : ℂ)⁻¹) * ∑ n ∈ Finset.range (k ^ 2), f n)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f n)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hsq (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (4 * M / ε)
  set K : ℕ := max (max K₁ K₂) 1
  have hK1 : K₁ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : K₂ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_pos : 1 ≤ K := le_max_right _ _
  refine ⟨K ^ 2, fun N hN => ?_⟩
  rw [dist_zero_right]
  set k : ℕ := Nat.sqrt N
  have hk_ge_K : K ≤ k := Nat.le_sqrt.mpr (by simpa [sq] using hN)
  have hk_pos : 1 ≤ k := le_trans hK_pos hk_ge_K
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_le_N : k ^ 2 ≤ N := by
    simpa [sq] using Nat.sqrt_le N
  have hN_lt : N < (k + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by
    have : 1 ≤ k ^ 2 := one_le_pow₀ hk_pos
    omega)
  have hk2_cne : ((k ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    have : 1 ≤ k ^ 2 := one_le_pow₀ hk_pos
    omega)
  -- Split the Birkhoff sum at k²
  have hsplit :
      ∑ n ∈ Finset.range N, f n =
        (∑ n ∈ Finset.range (k ^ 2), f n) + ∑ n ∈ Finset.Ico (k ^ 2) N, f n := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have h1 := Finset.mem_range.mp hx1
      have h2 := (Finset.mem_Ico.mp hx2).1
      omega)]
    congr 1
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdecomp :
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f n =
        (((k ^ 2 : ℂ) / (N : ℂ)) * (((k ^ 2 : ℂ)⁻¹) * ∑ n ∈ Finset.range (k ^ 2), f n)) +
          ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Ico (k ^ 2) N, f n := by
    rw [hsplit, mul_add]
    congr 1
    have hk2_cne' : (k ^ 2 : ℂ) ≠ 0 := by simpa using hk2_cne
    rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hk2_cne', one_div]
  -- Bound the main term by ‖S(k²)‖ < ε / 2
  have hterm1 :
      ‖((k ^ 2 : ℂ) / (N : ℂ)) * (((k ^ 2 : ℂ)⁻¹) * ∑ n ∈ Finset.range (k ^ 2), f n)‖ < ε / 2 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have hratio : (k : ℝ) ^ 2 / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast hk2_le_N
    have hsq_lt : ‖((k ^ 2 : ℂ)⁻¹) * ∑ n ∈ Finset.range (k ^ 2), f n‖ < ε / 2 := by
      have := hK₁ k (le_trans hK1 hk_ge_K)
      rwa [dist_zero_right] at this
    calc
      (k : ℝ) ^ 2 / (N : ℝ) * ‖((k ^ 2 : ℂ)⁻¹) * ∑ n ∈ Finset.range (k ^ 2), f n‖
        ≤ 1 * ‖((k ^ 2 : ℂ)⁻¹) * ∑ n ∈ Finset.range (k ^ 2), f n‖ :=
          mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
      _ = ‖((k ^ 2 : ℂ)⁻¹) * ∑ n ∈ Finset.range (k ^ 2), f n‖ := one_mul _
      _ < ε / 2 := hsq_lt
  -- Bound the remainder term by 2 M / k < ε / 2
  have hterm2 :
      ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Ico (k ^ 2) N, f n‖ < ε / 2 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hdiff_nat : N - k ^ 2 ≤ 2 * k := by
      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    have hsum_Ico : ‖∑ n ∈ Finset.Ico (k ^ 2) N, f n‖ ≤ (2 * (k : ℝ)) * M := by
      calc
        ‖∑ n ∈ Finset.Ico (k ^ 2) N, f n‖
          ≤ ∑ n ∈ Finset.Ico (k ^ 2) N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico (k ^ 2) N, M := Finset.sum_le_sum fun n _ => hf n
        _ = ((N - k ^ 2 : ℕ) : ℝ) * M := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (2 * (k : ℝ)) * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM
            exact_mod_cast hdiff_nat
    have hk2_le_N_r : (k : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hk2_le_N
    have hinv_le : (N : ℝ)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hk_rpos 2) hk2_le_N_r
    have hK2_lt_k : 4 * M / ε < (k : ℝ) := lt_of_lt_of_le hK₂ (by exact_mod_cast le_trans hK2 hk_ge_K)
    calc
      (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Ico (k ^ 2) N, f n‖
        ≤ ((k : ℝ) ^ 2)⁻¹ * ((2 * (k : ℝ)) * M) :=
          mul_le_mul hinv_le hsum_Ico (norm_nonneg _) (by positivity)
      _ = 2 * M / (k : ℝ) := by
          field_simp [hk_rpos.ne']
      _ < ε / 2 := by
          rw [div_lt_iff₀ hk_rpos]
          have hmul := (div_lt_iff₀ hε).mp hK2_lt_k
          linarith
  rw [hdecomp]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- Almost-everywhere convergence to zero of Birkhoff averages of shifted mean-zero cylinder
observables under power-law $p$-adic Fourier decay. -/
theorem padic_birkhoff_tendsto_zero_ae (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [MeasureTheory.IsProbabilityMeasure μ]
    {C δ : ℝ} (hdec : HasPowerLawPadicFourierDecay p μ C δ)
    {L : ℕ} (hL : 1 ≤ L)
    (g : ZMod (p ^ L) → ℂ) (hg : ∑ y : ZMod (p ^ L), g y = 0) :
    ∀ᵐ x ∂μ,
      Filter.Tendsto
        (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, padicShiftedObs p n L g x)
        Filter.atTop (nhds 0) := by
  obtain ⟨K_const, hK_nonneg, hvar⟩ := padic_birkhoff_L2_variance_bound p μ hdec hL g hg
  set S : ℕ → ℤ_[p] → ℂ :=
    fun N x => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, padicShiftedObs p n L g x
  set M_g : ℝ := ∑ y : ZMod (p ^ L), ‖g y‖
  have hMg_nonneg : 0 ≤ M_g := Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- Step 1: For every m : ℕ, Borel-Cantelli gives ‖S (k^2) x‖ < 1 / (m + 1) eventually a.e.
  have hae_m : ∀ m : ℕ,
      ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in Filter.atTop, ‖S (k ^ 2) x‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    set E : ℕ → Set ℤ_[p] := fun k => {x : ℤ_[p] | ε ≤ ‖S (k ^ 2) x‖}
    have hmarkov : ∀ k : ℕ, 1 ≤ k →
        μ.real (E k) ≤ (K_const / ε ^ 2) * (1 / ((k : ℝ) ^ 2)) := by
      intro k hk
      have hk2_ge1 : 1 ≤ k ^ 2 := one_le_pow₀ hk
      have hmeas_S : Measurable (S (k ^ 2)) :=
        measurable_const.mul
          (Finset.measurable_sum _ fun n _ => measurable_padicShiftedObs p n L g)
      have hbound_S : ∀ x : ℤ_[p], ‖S (k ^ 2) x‖ ^ 2 ≤ M_g ^ 2 := by
        intro x
        have hS_le : ‖S (k ^ 2) x‖ ≤ M_g := by
          simp only [S, norm_mul, norm_inv, Nat.cast_pow, norm_pow, Complex.norm_natCast]
          have hk2_rpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
          calc
            ((k : ℝ) ^ 2)⁻¹ * ‖∑ n ∈ Finset.range (k ^ 2), padicShiftedObs p n L g x‖
              ≤ ((k : ℝ) ^ 2)⁻¹ * ∑ n ∈ Finset.range (k ^ 2), ‖padicShiftedObs p n L g x‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ ≤ ((k : ℝ) ^ 2)⁻¹ * ∑ _n ∈ Finset.range (k ^ 2), M_g :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun n _ => norm_padicShiftedObs_le p n L g x)
                  (by positivity)
            _ = M_g := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
                field_simp [hk2_rpos.ne']
        exact pow_le_pow_left₀ (norm_nonneg _) hS_le 2
      have hint_sq : Integrable (fun x => ‖S (k ^ 2) x‖ ^ 2) μ := by
        refine Integrable.of_bound ((hmeas_S.norm.pow_const 2).aestronglyMeasurable) (M_g ^ 2)
          (ae_of_all μ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hbound_S x
      have hset_eq : E k = {x : ℤ_[p] | ε ^ 2 ≤ ‖S (k ^ 2) x‖ ^ 2} := by
        ext x
        simp only [E, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact pow_le_pow_left₀ hε_pos.le h 2
        · intro h
          nlinarith [norm_nonneg (S (k ^ 2) x)]
      have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun x => sq_nonneg (‖S (k ^ 2) x‖)) hint_sq (ε ^ 2)
      rw [← hset_eq] at hmk
      have hv := hvar (k ^ 2) hk2_ge1
      have hv' : ∫ x : ℤ_[p], ‖S (k ^ 2) x‖ ^ 2 ∂μ ≤ K_const / ((k : ℝ) ^ 2) := by
        simpa [S, Nat.cast_pow] using hv
      have hle : ε ^ 2 * μ.real (E k) ≤ K_const / ((k : ℝ) ^ 2) := le_trans hmk hv'
      have hε2_pos : 0 < ε ^ 2 := pow_pos hε_pos 2
      calc
        μ.real (E k)
          = (ε ^ 2)⁻¹ * (ε ^ 2 * μ.real (E k)) := by field_simp [hε2_pos.ne']
        _ ≤ (ε ^ 2)⁻¹ * (K_const / ((k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε2_pos.le)
        _ = (K_const / ε ^ 2) * (1 / ((k : ℝ) ^ 2)) := by ring
    have hsumm_pseries : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hsumm_dom :
        Summable (fun k : ℕ => (if k = 0 then (1 : ℝ) else 0) +
          (K_const / ε ^ 2) * (1 / ((k : ℝ) ^ 2))) := by
      refine Summable.add ?_ (hsumm_pseries.mul_left _)
      exact summable_of_ne_finset_zero (s := {0}) fun k hk => by
        simp only [Finset.mem_singleton] at hk
        simp [hk]
    have hsumm_real : Summable (fun k : ℕ => μ.real (E k)) := by
      refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.measureReal_nonneg) (fun k => ?_)
        hsumm_dom
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hle1 : μ.real (E 0) ≤ 1 := by
          calc
            μ.real (E 0) ≤ μ.real Set.univ := MeasureTheory.measureReal_mono (Set.subset_univ _)
            _ = 1 := MeasureTheory.probReal_univ
        have hnonneg2 : 0 ≤ (K_const / ε ^ 2) * (1 / ((0 : ℝ) ^ 2)) := by positivity
        simp only [ite_true, Nat.cast_zero]
        linarith
      · simp only [Nat.ne_of_gt hk, ite_false, zero_add]
        exact hmarkov k hk
    have htsum_ne_top : (∑' k : ℕ, μ (E k)) ≠ ∞ := by
      have hconv : (fun k : ℕ => μ (E k)) = fun k : ℕ => ENNReal.ofReal (μ.real (E k)) := by
        funext k
        exact (MeasureTheory.ofReal_measureReal (μ := μ) (s := E k)).symm
      rw [hconv]
      exact hsumm_real.tsum_ofReal_ne_top
    filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with x hx
    filter_upwards [hx] with k hk
    exact not_le.mp hk
  -- Step 2: Intersect over all m : ℕ and apply deterministic bridging from squares to all N
  have hae_all :
      ∀ᵐ x ∂μ, ∀ m : ℕ, ∀ᶠ k : ℕ in Filter.atTop, ‖S (k ^ 2) x‖ < 1 / ((m : ℝ) + 1) :=
    MeasureTheory.ae_all_iff.mpr hae_m
  filter_upwards [hae_all] with x hx
  have hsq : Filter.Tendsto (fun k : ℕ => S (k ^ 2) x) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hx m)
    refine ⟨K, fun k hk => ?_⟩
    rw [dist_zero_right]
    exact lt_trans (hK k hk) hm
  exact birkhoff_tendsto_zero_of_sq_tendsto_zero hMg_nonneg
    (fun n => norm_padicShiftedObs_le p n L g x) (by simpa [S, Nat.cast_pow] using hsq)

/-- **Theorem 1.6(a)** (End-to-end $\mu$-a.e. base-$p$ normality on `ℤ_[p]`):
Every Borel probability measure `μ` on `ℤ_[p]` with power-law $p$-adic Fourier decay gives
full measure to base-$p$ normal $p$-adic integers across every block length `L ≥ 1` and
every base-$p$ digit block `a : ZMod (p ^ L)`. -/
theorem padic_base_p_normal_all_cylinders_ae (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [MeasureTheory.IsProbabilityMeasure μ]
    {C δ : ℝ} (hdec : HasPowerLawPadicFourierDecay p μ C δ) :
    ∀ᵐ x ∂μ, ∀ (L : ℕ), 1 ≤ L → ∀ (a : ZMod (p ^ L)),
      Filter.Tendsto
        (fun N : ℕ =>
          ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N,
            if (((PadicInt.toZModPow (p := p) (n + L) x).val / p ^ n : ℕ) : ZMod (p ^ L)) = a
            then (1 : ℝ) else 0)
        Filter.atTop (nhds ((p ^ L : ℝ)⁻¹)) := by
  rw [MeasureTheory.ae_all_iff]
  intro L
  by_cases hL : 1 ≤ L
  · suffices h :
        ∀ᵐ x ∂μ, ∀ (a : ZMod (p ^ L)),
          Filter.Tendsto
            (fun N : ℕ =>
              ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N,
                if (((PadicInt.toZModPow (p := p) (n + L) x).val / p ^ n : ℕ) : ZMod (p ^ L)) = a
                then (1 : ℝ) else 0)
            Filter.atTop (nhds ((p ^ L : ℝ)⁻¹)) by
      filter_upwards [h] with x hx _ a
      exact hx a
    rw [MeasureTheory.ae_all_iff]
    intro a
    set g : ZMod (p ^ L) → ℂ := fun y => (if y = a then (1 : ℂ) else 0) - ((p ^ L : ℂ)⁻¹)
    have hcard_ne : ((p ^ L : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero L (Fact.out : p.Prime).ne_zero)
    have hg : ∑ y : ZMod (p ^ L), g y = 0 := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [Nat.cast_pow] at hcard_ne ⊢
      rw [mul_inv_cancel₀ hcard_ne, sub_self]
    have hae := padic_birkhoff_tendsto_zero_ae p μ hdec hL g hg
    filter_upwards [hae] with x hx
    have hre :
        Filter.Tendsto
          (fun N : ℕ =>
            (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, padicShiftedObs p n L g x).re)
          Filter.atTop (nhds (0 : ℝ)) := by
      have h0 := (Complex.continuous_re.continuousAt.tendsto).comp hx
      simpa [Function.comp_def] using h0
    have hadd := hre.add_const ((p ^ L : ℝ)⁻¹)
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_rne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm_re : ∀ n : ℕ,
        (padicShiftedObs p n L g x).re =
          (if (((PadicInt.toZModPow (p := p) (n + L) x).val / p ^ n : ℕ) : ZMod (p ^ L)) = a
            then (1 : ℝ) else 0) - ((p ^ L : ℝ)⁻¹) := by
      intro n
      simp only [padicShiftedObs, UltrametricDEL.shiftedObs, g, Complex.sub_re]
      congr 1
      · split_ifs <;> simp
      · have hcast : ((p ^ L : ℂ)⁻¹) = (((p ^ L : ℝ)⁻¹ : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hcast, Complex.ofReal_re]
    have hinv_cast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hinv_cast, Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [hterm_re, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_rne, one_mul, sub_add_cancel]
  · exact Filter.Eventually.of_forall fun _ h => absurd h hL

end PadicNonlinearFourier.PadicNormalityAE
