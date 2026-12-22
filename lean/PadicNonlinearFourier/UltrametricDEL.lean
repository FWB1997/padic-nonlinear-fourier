import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Ultrametric DEL Fourier-$\ell^1$ Engine

This module formalizes the exact shifted-cylinder Fourier factorization, spectral gap,
explicit $O(n \log p)$ Dirichlet-kernel $\ell^1$ bound, ultrametric frequency separation,
and $O(1/N)$ DEL variance bound.

## Main definitions
* `shiftedObs`: shifts an `L`-cylinder observable on `ZMod (p ^ L)` to digits
  `n, n+1, ..., n+L-1` on `ZMod (p ^ (n + L))`.
* `dirichletBlockSum`: geometric character sum over the `p ^ n` lower digits.

## Main theorems
* `dft_shiftedObs_factorization`: exact factorization of `ZMod.dft (shiftedObs p n L g)`.
* `dft_shiftedObs_spectral_gap`: vanishing of `ZMod.dft (shiftedObs p n L g) ξ` when
  `g` has mean zero and `p ^ L ∣ ξ.val`.
* `dirichletBlockSum_slice_l1_bound`: explicit `3 + n * log p` $\ell^1$ bound on each
  nonzero residue slice of `dirichletBlockSum`.
* `shiftedObs_fourier_l1_bound`: normalized Fourier $\ell^1$ bound for shifted mean-zero
  cylinder observables.
* `ultrametric_frequency_separation`: non-cancellation of separated frequencies in an
  ultrametric normed field.
* `del_variance_O_inv_N`: $O(1/N)$ variance bound from off-diagonal geometric decay.
-/

namespace PadicNonlinearFourier.UltrametricDEL

open scoped Real
open Finset

/-! ### Helper lemmas on `ZMod` summation and characters -/

private lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α]
    (f : ZMod N → α) :
    ∑ x : ZMod N, f x = ∑ k ∈ Finset.range N, f (k : ZMod N) := by
  let e : ZMod N ≃ Fin N :=
    { toFun := fun x => ⟨x.val, x.val_lt⟩
      invFun := fun k => (k.val : ZMod N)
      left_inv := fun x => ZMod.natCast_zmod_val x
      right_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
  rw [Fintype.sum_equiv e f (fun k : Fin N => f (k.val : ZMod N)) (fun x => by
    simp [e])]
  exact Fin.sum_univ_eq_sum_range (fun k => f (k : ZMod N)) N

private lemma sum_range_mul_eq_sum_prod {a b : ℕ} {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) :
    ∑ k ∈ Finset.range (a * b), f k =
      ∑ r ∈ Finset.range a, ∑ q ∈ Finset.range b, f (r + a * q) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun k _ => (k % a, k / a)) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k < a * b := Finset.mem_range.mp hk
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · simp at hk'
      · exact hpos
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k ha),
      Finset.mem_range.mpr ?_⟩
    exact Nat.div_lt_of_lt_mul hk'
  · intro k₁ _ k₂ _ h
    have h1 : k₁ % a = k₂ % a := congrArg Prod.fst h
    have h2 : k₁ / a = k₂ / a := congrArg Prod.snd h
    calc
      k₁ = a * (k₁ / a) + k₁ % a := (Nat.div_add_mod k₁ a).symm
      _ = a * (k₂ / a) + k₂ % a := by rw [h1, h2]
      _ = k₂ := Nat.div_add_mod k₂ a
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hr, hq⟩
    have hr' : p.1 < a := Finset.mem_range.mp hr
    have hq' : p.2 < b := Finset.mem_range.mp hq
    refine ⟨p.1 + a * p.2, Finset.mem_range.mpr ?_, ?_⟩
    · calc
        p.1 + a * p.2 < a + a * p.2 := Nat.add_lt_add_right hr' _
        _ = a * (p.2 + 1) := by ring
        _ ≤ a * b := Nat.mul_le_mul_left a hq'
    · ext
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
      · rw [Nat.add_mul_div_left _ _ (by omega : 0 < a), Nat.div_eq_of_lt hr', zero_add]
  · intro k _
    have h := Nat.mod_add_div k a
    rw [h]

private lemma stdAddChar_neg_natCast_mul {N : ℕ} [NeZero N] (m : ℕ) (ξ : ZMod N) :
    ZMod.stdAddChar (N := N) (-((m : ZMod N) * ξ)) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((m * ξ.val : ℕ) : ℂ) / (N : ℂ))) := by
  have hcast : -((m : ZMod N) * ξ) = ((-((m * ξ.val : ℕ) : ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma stdAddChar_pow_shift {p n L : ℕ} [NeZero (p ^ L)] [NeZero (p ^ (n + L))]
    (q : ℕ) (ξ : ZMod (p ^ (n + L))) :
    ZMod.stdAddChar (N := p ^ (n + L))
        (-(((p ^ n * q : ℕ) : ZMod (p ^ (n + L))) * ξ)) =
      ZMod.stdAddChar (N := p ^ L)
        (-((q : ZMod (p ^ L)) * (ξ.val : ZMod (p ^ L)))) := by
  have hpn_ne : ((p ^ n : ℕ) : ℂ) ≠ 0 := by
    have hne : p ^ (n + L) ≠ 0 := NeZero.ne (p ^ (n + L))
    rw [pow_add] at hne
    exact Nat.cast_ne_zero.mpr (left_ne_zero_of_mul hne)
  rw [stdAddChar_neg_natCast_mul (N := p ^ (n + L))]
  have hcast2 : -((q : ZMod (p ^ L)) * (ξ.val : ZMod (p ^ L))) =
      ((-((q * ξ.val : ℕ) : ℤ) : ℤ) : ZMod (p ^ L)) := by
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
  rw [hcast2, ZMod.stdAddChar_coe]
  congr 1
  have hpow : ((p ^ (n + L) : ℕ) : ℂ) = ((p ^ n : ℕ) : ℂ) * ((p ^ L : ℕ) : ℂ) := by
    rw [pow_add, Nat.cast_mul]
  rw [hpow]
  push_cast at hpn_ne ⊢
  field_simp [hpn_ne]

/-! ### Section 1: Exact Shifted-Cylinder Fourier Factorization & Spectral Gap -/

/-- The `n`-shifted `L`-cylinder observable on `ZMod (p ^ (n + L))`, reading digits
`n, n+1, ..., n+L-1` of the base-`p` expansion of `x`. -/
def shiftedObs (p n L : ℕ) (g : ZMod (p ^ L) → ℂ) (x : ZMod (p ^ (n + L))) : ℂ :=
  g ((x.val / p ^ n : ℕ) : ZMod (p ^ L))

/-- The geometric Dirichlet block sum over the lower `n` base-`p` digits. -/
noncomputable def dirichletBlockSum (p n L : ℕ) [NeZero (p ^ (n + L))]
    (ξ : ZMod (p ^ (n + L))) : ℂ :=
  ∑ r ∈ Finset.range (p ^ n),
    ZMod.stdAddChar (N := p ^ (n + L)) (-(ξ * (r : ZMod (p ^ (n + L)))))

/-- **Theorem 1**: Exact Fourier factorization of a shifted `L`-cylinder observable. -/
theorem dft_shiftedObs_factorization (p n L : ℕ) [NeZero (p ^ L)] [NeZero (p ^ (n + L))]
    (g : ZMod (p ^ L) → ℂ) (ξ : ZMod (p ^ (n + L))) :
    ZMod.dft (shiftedObs p n L g) ξ =
      dirichletBlockSum p n L ξ * ZMod.dft g (ξ.val : ZMod (p ^ L)) := by
  have hpn_pos : 0 < p ^ n := by
    have hne : p ^ (n + L) ≠ 0 := NeZero.ne (p ^ (n + L))
    rw [pow_add] at hne
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
  rw [ZMod.dft_apply, ZMod.dft_apply, sum_zmod_eq_sum_range, sum_zmod_eq_sum_range]
  have hpow : p ^ (n + L) = p ^ n * p ^ L := pow_add p n L
  rw [show Finset.range (p ^ (n + L)) = Finset.range (p ^ n * p ^ L) by rw [hpow],
    sum_range_mul_eq_sum_prod]
  rw [dirichletBlockSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hr' : r < p ^ n := Finset.mem_range.mp hr
  have hq' : q < p ^ L := Finset.mem_range.mp hq
  have hlt : r + p ^ n * q < p ^ (n + L) := by
    rw [hpow]
    calc
      r + p ^ n * q < p ^ n + p ^ n * q := Nat.add_lt_add_right hr' _
      _ = p ^ n * (q + 1) := by ring
      _ ≤ p ^ n * p ^ L := Nat.mul_le_mul_left _ hq'
  have hval : ((r + p ^ n * q : ℕ) : ZMod (p ^ (n + L))).val = r + p ^ n * q :=
    ZMod.val_natCast_of_lt hlt
  have hdiv : (r + p ^ n * q) / p ^ n = q := by
    rw [Nat.add_mul_div_left _ _ hpn_pos, Nat.div_eq_of_lt hr', zero_add]
  have hobs : shiftedObs p n L g ((r + p ^ n * q : ℕ) : ZMod (p ^ (n + L))) =
      g (q : ZMod (p ^ L)) := by
    simp only [shiftedObs, hval, hdiv]
  rw [hobs, smul_eq_mul, smul_eq_mul]
  have hchar :
      ZMod.stdAddChar (N := p ^ (n + L)) (-(((r + p ^ n * q : ℕ) : ZMod (p ^ (n + L))) * ξ)) =
        ZMod.stdAddChar (N := p ^ (n + L)) (-(ξ * (r : ZMod (p ^ (n + L))))) *
          ZMod.stdAddChar (N := p ^ L) (-((q : ZMod (p ^ L)) * (ξ.val : ZMod (p ^ L)))) := by
    have hsplit : -(((r + p ^ n * q : ℕ) : ZMod (p ^ (n + L))) * ξ) =
        -(ξ * (r : ZMod (p ^ (n + L)))) +
          -(((p ^ n * q : ℕ) : ZMod (p ^ (n + L))) * ξ) := by
      push_cast
      ring
    rw [hsplit, AddChar.map_add_eq_mul, stdAddChar_pow_shift]
  rw [hchar, mul_assoc]

/-- **Theorem 2**: Spectral gap for shifted mean-zero cylinder observables. -/
theorem dft_shiftedObs_spectral_gap (p n L : ℕ) [NeZero (p ^ L)] [NeZero (p ^ (n + L))]
    (g : ZMod (p ^ L) → ℂ) (hg : ∑ y : ZMod (p ^ L), g y = 0)
    (ξ : ZMod (p ^ (n + L))) (hdiv : p ^ L ∣ ξ.val) :
    ZMod.dft (shiftedObs p n L g) ξ = 0 := by
  rw [dft_shiftedObs_factorization]
  have hzero : (ξ.val : ZMod (p ^ L)) = 0 := (ZMod.natCast_eq_zero_iff ξ.val (p ^ L)).mpr hdiv
  rw [hzero, ZMod.dft_apply_zero, hg, mul_zero]

/-! ### Section 2: Explicit $O(n \log p)$ Dirichlet-Kernel $\ell^1$ Bound -/

private lemma norm_exp_neg_two_pi_I_mul (θ : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))‖ = 1 := by
  have h : -(2 * Real.pi * Complex.I * (θ : ℂ)) = ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_one_sub_exp_neg_two_pi_I_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))‖ = 2 * Real.sin (Real.pi * θ) := by
  have hfac :
      1 - Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) =
        Complex.exp (-(Real.pi * Complex.I * (θ : ℂ))) *
          (Complex.exp (Real.pi * Complex.I * (θ : ℂ)) -
            Complex.exp (-(Real.pi * Complex.I * (θ : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : -(Real.pi * Complex.I * (θ : ℂ)) + Real.pi * Complex.I * (θ : ℂ) = 0 := by ring
    have h2 : -(Real.pi * Complex.I * (θ : ℂ)) + -(Real.pi * Complex.I * (θ : ℂ)) =
        -(2 * Real.pi * Complex.I * (θ : ℂ)) := by ring
    rw [h1, h2, Complex.exp_zero]
  have hsin :
      Complex.exp (Real.pi * Complex.I * (θ : ℂ)) -
        Complex.exp (-(Real.pi * Complex.I * (θ : ℂ))) =
        2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : ((Real.pi * θ : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I * (θ : ℂ) := by
      push_cast; ring
    have h2 : -((Real.pi * θ : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I * (θ : ℂ)) := by
      push_cast; ring
    rw [h1, h2]
    field_simp
    rw [Complex.I_sq]
    ring
  rw [hfac, hsin, norm_mul]
  have hnorm_exp : ‖Complex.exp (-(Real.pi * Complex.I * (θ : ℂ)))‖ = 1 := by
    have h : -(Real.pi * Complex.I * (θ : ℂ)) = ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_exp, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ0)
      (by nlinarith [Real.pi_pos])
  rw [abs_of_pos hsin_pos]

private lemma norm_geom_sum_exp_le_self (M : ℕ) (θ : ℝ) :
    ‖∑ r ∈ Finset.range M, (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))) ^ r‖ ≤
      (M : ℝ) := by
  calc
    ‖∑ r ∈ Finset.range M, (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))) ^ r‖
      ≤ ∑ r ∈ Finset.range M, ‖(Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))) ^ r‖ :=
        norm_sum_le _ _
    _ = ∑ _r ∈ Finset.range M, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_pow, norm_exp_neg_two_pi_I_mul, one_pow]
    _ = (M : ℝ) := by simp

private lemma norm_geom_sum_exp_le_inv_sin (M : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ‖∑ r ∈ Finset.range M, (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))) ^ r‖ ≤
      1 / Real.sin (Real.pi * θ) := by
  set w : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))
  have hw_norm : ‖w‖ = 1 := norm_exp_neg_two_pi_I_mul θ
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ0) (by nlinarith [Real.pi_pos])
  have h1w : ‖1 - w‖ = 2 * Real.sin (Real.pi * θ) :=
    norm_one_sub_exp_neg_two_pi_I_mul hθ0 hθ1
  have hw_ne : w ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at h1w
    linarith
  rw [geom_sum_eq hw_ne, norm_div, norm_sub_rev w 1, h1w]
  have hnum : ‖w ^ M - 1‖ ≤ 2 := by
    calc
      ‖w ^ M - 1‖ ≤ ‖w ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hw_norm, one_pow, norm_one]
      _ = 2 := by norm_num
  calc
    ‖w ^ M - 1‖ / (2 * Real.sin (Real.pi * θ))
      ≤ 2 / (2 * Real.sin (Real.pi * θ)) := by
        exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / Real.sin (Real.pi * θ) := by
        field_simp [hsin_pos.ne']

private lemma two_mul_min_le_sin_pi_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    2 * min θ (1 - θ) ≤ Real.sin (Real.pi * θ) := by
  rcases le_total θ (1 / 2) with hhalf | hhalf
  · have hmin : min θ (1 - θ) = θ := min_eq_left (by linarith)
    rw [hmin]
    have h := Real.mul_le_sin (x := Real.pi * θ) (by positivity) (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by
      field_simp [Real.pi_pos.ne']
    linarith
  · have hmin : min θ (1 - θ) = 1 - θ := min_eq_right (by linarith)
    rw [hmin]
    have h := Real.mul_le_sin (x := Real.pi * (1 - θ)) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * (1 - θ)) = 2 * (1 - θ) := by
      field_simp [Real.pi_pos.ne']
    have hsin : Real.sin (Real.pi * (1 - θ)) = Real.sin (Real.pi * θ) := by
      have : Real.pi * (1 - θ) = Real.pi - Real.pi * θ := by ring
      rw [this, Real.sin_pi_sub]
    linarith

private lemma dirichletBlockSum_eq_geom_sum (p n L k : ℕ) [NeZero (p ^ (n + L))] :
    dirichletBlockSum p n L (k : ZMod (p ^ (n + L))) =
      ∑ r ∈ Finset.range (p ^ n),
        (Complex.exp (-(2 * Real.pi * Complex.I *
          Complex.ofReal ((k : ℝ) / ((p ^ (n + L) : ℕ) : ℝ))))) ^ r := by
  rw [dirichletBlockSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcast : -((k : ZMod (p ^ (n + L))) * (r : ZMod (p ^ (n + L)))) =
      ((-((k * r : ℕ) : ℤ) : ℤ) : ZMod (p ^ (n + L))) := by
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
  rw [hcast, ZMod.stdAddChar_coe, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma dirichletBlockSum_norm_le (p n L k : ℕ) [NeZero (p ^ (n + L))] :
    ‖dirichletBlockSum p n L (k : ZMod (p ^ (n + L)))‖ ≤ ((p ^ n : ℕ) : ℝ) := by
  rw [dirichletBlockSum_eq_geom_sum]
  exact norm_geom_sum_exp_le_self (p ^ n) ((k : ℝ) / ((p ^ (n + L) : ℕ) : ℝ))

private lemma dirichletBlockSum_norm_le_inv_sin (p n L k : ℕ) [NeZero (p ^ (n + L))]
    (hk0 : 0 < k) (hk1 : k < p ^ (n + L)) :
    ‖dirichletBlockSum p n L (k : ZMod (p ^ (n + L)))‖ ≤
      1 / Real.sin (Real.pi * ((k : ℝ) / ((p ^ (n + L) : ℕ) : ℝ))) := by
  rw [dirichletBlockSum_eq_geom_sum]
  have hden_pos : (0 : ℝ) < ((p ^ (n + L) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (p ^ (n + L))))
  have hθ0 : 0 < (k : ℝ) / ((p ^ (n + L) : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr hk0) hden_pos
  have hθ1 : (k : ℝ) / ((p ^ (n + L) : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hden_pos]
    exact_mod_cast hk1
  exact norm_geom_sum_exp_le_inv_sin (p ^ n) hθ0 hθ1

private lemma harmonic_sum_le_one_add_log :
    ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hdiv_pos : (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm_pos hm1_pos
      have hstep := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hstep
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hm1_pos.ne']
        ring
      linarith
    linarith

/-- **Theorem 3**: Explicit `3 + n * log p` $\ell^1$ bound on every nonzero residue slice
of the Dirichlet block sum. -/
theorem dirichletBlockSum_slice_l1_bound (p n L a : ℕ) [NeZero (p ^ (n + L))]
    (hp : 2 ≤ p) (hL : 1 ≤ L) (ha_pos : 1 ≤ a) (ha_lt : a < p ^ L) :
    (1 / (p ^ n : ℝ)) *
      ∑ j ∈ Finset.range (p ^ n),
        ‖dirichletBlockSum p n L ((a + j * p ^ L : ℕ) : ZMod (p ^ (n + L)))‖ ≤
      3 + (n : ℝ) * Real.log (p : ℝ) := by
  set M : ℕ := p ^ n
  set Q : ℕ := p ^ L
  have hp_pos : 0 < p := by omega
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero n hp_pos.ne')
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero (pow_ne_zero L hp_pos.ne')
  have hQ_ge2 : 2 ≤ Q := le_trans hp (Nat.le_self_pow (by omega : L ≠ 0) p)
  have hMQ : p ^ (n + L) = M * Q := pow_add p n L
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  -- Pointwise trivial bound: each normalized term is ≤ 1
  have htriv : ∀ j : ℕ,
      (1 / (M : ℝ)) * ‖dirichletBlockSum p n L ((a + j * Q : ℕ) : ZMod (p ^ (n + L)))‖ ≤ 1 := by
    intro j
    have hle : ‖dirichletBlockSum p n L ((a + j * Q : ℕ) : ZMod (p ^ (n + L)))‖ ≤ (M : ℝ) :=
      dirichletBlockSum_norm_le p n L (a + j * Q)
    calc
      (1 / (M : ℝ)) * ‖dirichletBlockSum p n L ((a + j * Q : ℕ) : ZMod (p ^ (n + L)))‖
        ≤ (1 / (M : ℝ)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hM_rpos.ne']
  have hM_cast : (p : ℝ) ^ n = (M : ℝ) := by simp [M]
  -- Case split on n = 0 vs n ≥ 1 (so M ≥ 2)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hM1 : M = 1 := by simp [M]
    rw [hM_cast, show Finset.range M = Finset.range 1 by rw [hM1]]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero]
    have h0 := htriv 0
    simp only [zero_mul, add_zero] at h0
    linarith
  · have hM_ge2 : 2 ≤ M := le_trans hp (Nat.le_self_pow (by omega : n ≠ 0) p)
    -- Pointwise interior bound for 1 ≤ j ≤ M - 2
    have hinterior : ∀ j : ℕ, 1 ≤ j → j ≤ M - 2 →
        (1 / (M : ℝ)) * ‖dirichletBlockSum p n L ((a + j * Q : ℕ) : ZMod (p ^ (n + L)))‖ ≤
          1 / (2 * (j : ℝ)) + 1 / (2 * ((M - 1 - j : ℕ) : ℝ)) := by
      intro j hj1 hj2
      set θ : ℝ := ((a + j * Q : ℕ) : ℝ) / ((p ^ (n + L) : ℕ) : ℝ)
      have hMQ_r : ((p ^ (n + L) : ℕ) : ℝ) = (M : ℝ) * (Q : ℝ) := by exact_mod_cast hMQ
      have hMQ_rpos : (0 : ℝ) < ((p ^ (n + L) : ℕ) : ℝ) := by rw [hMQ_r]; positivity
      have hk0 : 0 < a + j * Q := by omega
      have hk1 : a + j * Q < p ^ (n + L) := by
        rw [hMQ]
        calc
          a + j * Q < Q + j * Q := Nat.add_lt_add_right ha_lt _
          _ = (j + 1) * Q := by ring
          _ ≤ M * Q := Nat.mul_le_mul_right Q (by omega)
      have hθ0 : 0 < θ := div_pos (Nat.cast_pos.mpr hk0) hMQ_rpos
      have hθ1 : θ < 1 := by
        rw [div_lt_one hMQ_rpos]
        exact_mod_cast hk1
      have hj_rpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmj_rpos : (0 : ℝ) < ((M - 1 - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hθ_ge : (j : ℝ) / (M : ℝ) ≤ θ := by
        rw [div_le_div_iff₀ hM_rpos hMQ_rpos, hMQ_r]
        have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        push_cast
        nlinarith [hM_rpos, hQ_rpos]
      have h1mθ_ge : ((M - 1 - j : ℕ) : ℝ) / (M : ℝ) ≤ 1 - θ := by
        have h1mθ_eq : 1 - θ = ((M * Q - (a + j * Q) : ℕ) : ℝ) / ((p ^ (n + L) : ℕ) : ℝ) := by
          have hle_nat : a + j * Q ≤ M * Q := by
            rw [← hMQ]; exact hk1.le
          rw [Nat.cast_sub hle_nat, sub_div]
          have : ((M * Q : ℕ) : ℝ) / ((p ^ (n + L) : ℕ) : ℝ) = 1 := by
            rw [hMQ_r, Nat.cast_mul]
            exact div_self (by positivity)
          rw [this]
        rw [h1mθ_eq, div_le_div_iff₀ hM_rpos hMQ_rpos, hMQ_r]
        have hnat : (M - 1 - j) * Q ≤ M * Q - (a + j * Q) := by
          have h1 : (M - 1 - j) * Q + (j + 1) * Q = M * Q := by
            rw [← add_mul]
            have : M - 1 - j + (j + 1) = M := by omega
            rw [this]
          have h2 : a + j * Q ≤ (j + 1) * Q := by
            calc
              a + j * Q ≤ Q + j * Q := Nat.add_le_add_right ha_lt.le _
              _ = (j + 1) * Q := by ring
          omega
        have hreal : (((M - 1 - j) * Q : ℕ) : ℝ) ≤ ((M * Q - (a + j * Q) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hreal ⊢
        nlinarith [hM_rpos]
      have hmin_ge : min ((j : ℝ) / (M : ℝ)) (((M - 1 - j : ℕ) : ℝ) / (M : ℝ)) ≤ min θ (1 - θ) :=
        min_le_min hθ_ge h1mθ_ge
      have hsin_ge : 2 * min ((j : ℝ) / (M : ℝ)) (((M - 1 - j : ℕ) : ℝ) / (M : ℝ)) ≤
          Real.sin (Real.pi * θ) :=
        le_trans (mul_le_mul_of_nonneg_left hmin_ge (by norm_num))
          (two_mul_min_le_sin_pi_mul hθ0 hθ1)
      have hmin_pos : 0 < 2 * min ((j : ℝ) / (M : ℝ)) (((M - 1 - j : ℕ) : ℝ) / (M : ℝ)) := by
        apply mul_pos (by norm_num)
        exact lt_min (div_pos hj_rpos hM_rpos) (div_pos hmj_rpos hM_rpos)
      have hgeom :
          ‖dirichletBlockSum p n L ((a + j * Q : ℕ) : ZMod (p ^ (n + L)))‖ ≤
            1 / Real.sin (Real.pi * θ) :=
        dirichletBlockSum_norm_le_inv_sin p n L (a + j * Q) hk0 hk1
      have hstep :
          (1 / (M : ℝ)) *
            ‖dirichletBlockSum p n L ((a + j * Q : ℕ) : ZMod (p ^ (n + L)))‖ ≤
            (1 / (M : ℝ)) *
              (1 / (2 * min ((j : ℝ) / (M : ℝ)) (((M - 1 - j : ℕ) : ℝ) / (M : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_trans hgeom (one_div_le_one_div_of_le hmin_pos hsin_ge)
      refine le_trans hstep ?_
      rcases le_total ((j : ℝ) / (M : ℝ)) (((M - 1 - j : ℕ) : ℝ) / (M : ℝ)) with hle | hle
      · rw [min_eq_left hle]
        have heq : (1 / (M : ℝ)) * (1 / (2 * ((j : ℝ) / (M : ℝ)))) = 1 / (2 * (j : ℝ)) := by
          field_simp [hM_rpos.ne', hj_rpos.ne']
        rw [heq]
        linarith [show 0 ≤ 1 / (2 * ((M - 1 - j : ℕ) : ℝ)) by positivity]
      · rw [min_eq_right hle]
        have heq : (1 / (M : ℝ)) * (1 / (2 * (((M - 1 - j : ℕ) : ℝ) / (M : ℝ)))) =
            1 / (2 * ((M - 1 - j : ℕ) : ℝ)) := by
          field_simp [hM_rpos.ne', hmj_rpos.ne']
        rw [heq]
        linarith [show 0 ≤ 1 / (2 * (j : ℝ)) by positivity]
    -- Split `range M = insert 0 (insert (M - 1) (Icc 1 (M - 2)))`
    have hrange_eq : Finset.range M = insert 0 (insert (M - 1) (Finset.Icc 1 (M - 2))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_notin : (0 : ℕ) ∉ insert (M - 1) (Finset.Icc 1 (M - 2)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hM1_notin : (M - 1) ∉ Finset.Icc 1 (M - 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hM_cast, Finset.mul_sum, hrange_eq, Finset.sum_insert h0_notin, Finset.sum_insert hM1_notin]
    have hsum_int :
        ∑ j ∈ Finset.Icc 1 (M - 2),
          (1 / (M : ℝ)) *
            ‖dirichletBlockSum p n L ((a + j * Q : ℕ) : ZMod (p ^ (n + L)))‖ ≤
          ∑ j ∈ Finset.Icc 1 (M - 2), (1 / (j : ℝ)) := by
      have h1 :
          ∑ j ∈ Finset.Icc 1 (M - 2),
            (1 / (M : ℝ)) *
              ‖dirichletBlockSum p n L ((a + j * Q : ℕ) : ZMod (p ^ (n + L)))‖ ≤
            ∑ j ∈ Finset.Icc 1 (M - 2),
              (1 / (2 * (j : ℝ)) + 1 / (2 * ((M - 1 - j : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        exact hinterior j hj1 hj2
      refine le_trans h1 ?_
      rw [Finset.sum_add_distrib]
      have hrev :
          ∑ j ∈ Finset.Icc 1 (M - 2), (1 / (2 * ((M - 1 - j : ℕ) : ℝ))) =
            ∑ j ∈ Finset.Icc 1 (M - 2), (1 / (2 * (j : ℝ))) := by
        refine Finset.sum_bij (fun j _ => M - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ h
          rcases Finset.mem_Icc.mp hj₁ with ⟨_, _⟩
          rcases Finset.mem_Icc.mp hj₂ with ⟨_, _⟩
          omega
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          exact ⟨M - 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _
          rfl
      rw [hrev, ← Finset.sum_add_distrib]
      refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      ring
    have hsub : Finset.Icc 1 (M - 2) ⊆ Finset.Icc 1 M := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      exact Finset.mem_Icc.mpr ⟨hj1, by omega⟩
    have hsum_le_M :
        ∑ j ∈ Finset.Icc 1 (M - 2), (1 / (j : ℝ)) ≤
          ∑ j ∈ Finset.Icc 1 M, (1 / (j : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
    have hharm := harmonic_sum_le_one_add_log M (by omega)
    have hlogM : Real.log (M : ℝ) = (n : ℝ) * Real.log (p : ℝ) := by
      simp only [M, Nat.cast_pow, Real.log_pow]
    have h0 := htriv 0
    have hlast := htriv (M - 1)
    have _ := hQ_ge2
    have _ := hlogp_nonneg
    linarith

/-- **Theorem 4**: Normalized Fourier $\ell^1$ bound for shifted mean-zero cylinder observables. -/
theorem shiftedObs_fourier_l1_bound (p n L : ℕ) [NeZero (p ^ L)] [NeZero (p ^ (n + L))]
    (hp : 2 ≤ p) (hL : 1 ≤ L) (g : ZMod (p ^ L) → ℂ)
    (hg : ∑ y : ZMod (p ^ L), g y = 0) :
    (1 / (p ^ (n + L) : ℝ)) *
      ∑ ξ : ZMod (p ^ (n + L)), ‖ZMod.dft (shiftedObs p n L g) ξ‖ ≤
      ((1 / (p ^ L : ℝ)) * ∑ η : ZMod (p ^ L), ‖ZMod.dft g η‖) *
        (3 + (n : ℝ) * Real.log (p : ℝ)) := by
  have hp_pos : 0 < p := by omega
  have hM_rpos : (0 : ℝ) < (p ^ n : ℝ) := by positivity
  have hQ_rpos : (0 : ℝ) < (p ^ L : ℝ) := by positivity
  rw [sum_zmod_eq_sum_range, sum_zmod_eq_sum_range (f := fun η => ‖ZMod.dft g η‖)]
  have hpow : p ^ (n + L) = p ^ L * p ^ n := by rw [pow_add, mul_comm]
  have hpow_r : (p ^ (n + L) : ℝ) = (p ^ L : ℝ) * (p ^ n : ℝ) := by exact_mod_cast hpow
  rw [show Finset.range (p ^ (n + L)) = Finset.range (p ^ L * p ^ n) by rw [hpow],
    sum_range_mul_eq_sum_prod]
  have hrew :
      (1 / (p ^ (n + L) : ℝ)) *
        ∑ a ∈ Finset.range (p ^ L), ∑ j ∈ Finset.range (p ^ n),
          ‖ZMod.dft (shiftedObs p n L g) ((a + p ^ L * j : ℕ) : ZMod (p ^ (n + L)))‖ =
        (1 / (p ^ L : ℝ)) *
          ∑ a ∈ Finset.range (p ^ L),
            ‖ZMod.dft g (a : ZMod (p ^ L))‖ *
              ((1 / (p ^ n : ℝ)) *
                ∑ j ∈ Finset.range (p ^ n),
                  ‖dirichletBlockSum p n L ((a + j * p ^ L : ℕ) : ZMod (p ^ (n + L)))‖) := by
    rw [hpow_r, ← one_div_mul_one_div, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, ← mul_assoc, mul_comm (‖ZMod.dft g (a : ZMod (p ^ L))‖), mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have ha' : a < p ^ L := Finset.mem_range.mp ha
    have hj' : j < p ^ n := Finset.mem_range.mp hj
    have hlt : a + j * p ^ L < p ^ (n + L) := by
      rw [hpow]
      calc
        a + j * p ^ L < p ^ L + j * p ^ L := Nat.add_lt_add_right ha' _
        _ = p ^ L * (j + 1) := by ring
        _ ≤ p ^ L * p ^ n := Nat.mul_le_mul_left _ hj'
    have hcomm : a + p ^ L * j = a + j * p ^ L := by ring
    rw [hcomm, dft_shiftedObs_factorization, norm_mul]
    have hval : ((a + j * p ^ L : ℕ) : ZMod (p ^ (n + L))).val = a + j * p ^ L :=
      ZMod.val_natCast_of_lt hlt
    have hmod : (((a + j * p ^ L : ℕ) : ZMod (p ^ (n + L))).val : ZMod (p ^ L)) =
        (a : ZMod (p ^ L)) := by
      rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    rw [hmod]
    ring
  rw [hrew, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' : a < p ^ L := Finset.mem_range.mp ha
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp [ZMod.dft_apply_zero, hg]
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact dirichletBlockSum_slice_l1_bound p n L a hp hL ha_pos ha'

/-! ### Section 3: Ultrametric Non-Cancellation & $O(1/N)$ DEL Variance Bound -/

/-- **Theorem 5**: Ultrametric frequency separation (non-cancellation of well-separated scales). -/
theorem ultrametric_frequency_separation {K : Type*} [NormedField K] [IsUltrametricDist K]
    {q : ℝ} (hq : 1 < q) {n n' L : ℕ} (hsep : n + L ≤ n') {η₁ η₂ : K}
    (h1 : ‖η₁‖ ≤ q ^ (n + L)) (h2 : q ^ (n' + 1) ≤ ‖η₂‖) :
    ‖η₂ - η₁‖ = ‖η₂‖ ∧ q ^ (n' + 1) ≤ ‖η₂ - η₁‖ := by
  have hlt_pow : q ^ (n + L) < q ^ (n' + 1) := pow_lt_pow_right₀ hq (by omega)
  have hlt : ‖η₁‖ < ‖η₂‖ := lt_of_le_of_lt h1 (lt_of_lt_of_le hlt_pow h2)
  have hne : ‖η₂‖ ≠ ‖-η₁‖ := by
    rw [norm_neg]
    exact ne_of_gt hlt
  have heq : ‖η₂ - η₁‖ = ‖η₂‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg,
      max_eq_left hlt.le]
  exact ⟨heq, heq ▸ h2⟩

private lemma summable_succ_pow_mul_geometric (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ k) * r ^ n) := by
  have hr_norm : ‖r‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr_norm
  have h2 : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  have hdom : Summable (fun n : ℕ => (2 : ℝ) ^ k * ((n : ℝ) ^ k * r ^ n + r ^ n)) :=
    (h1.add h2).mul_left ((2 : ℝ) ^ k)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  have hpow_le : ((n + 1 : ℝ) ^ k) ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_add, one_pow]
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h0le : (0 : ℝ) ≤ (0 : ℝ) ^ k := by positivity
      nlinarith
    · have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc
        ((n + 1 : ℝ) ^ k) ≤ (2 * (n : ℝ)) ^ k :=
          pow_le_pow_left₀ (by positivity) hn1 k
        _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
        _ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
          nlinarith
  calc
    ((n + 1 : ℝ) ^ k) * r ^ n
      ≤ ((2 : ℝ) ^ k * ((n : ℝ) ^ k + 1)) * r ^ n :=
        mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hr0 n)
    _ = (2 : ℝ) ^ k * ((n : ℝ) ^ k * r ^ n + r ^ n) := by ring

/-- **Theorem 6**: $O(1/N)$ DEL variance bound from uniform near-diagonal control and
geometric off-diagonal decay. -/
theorem del_variance_O_inv_N (C : ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (L d : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdiag : ∀ m n, |C m n| ≤ B)
    (hoff_upper : ∀ m n, m + L ≤ n → |C m n| ≤ B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n))
    (hoff_lower : ∀ m n, n + L ≤ m → |C m n| ≤ B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ m)) :
    ∃ K_const : ℝ, 0 ≤ K_const ∧
      ∀ N : ℕ, 1 ≤ N →
        (1 / (N : ℝ) ^ 2) * ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, |C m n| ≤
          K_const / (N : ℝ) := by
  have hsumm := summable_succ_pow_mul_geometric (2 * d + 1) hr0 hr1
  set S : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (2 * d + 1)) * r ^ k
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun k => by positivity
  refine ⟨2 * (L : ℝ) * B + 2 * B * S, by positivity, ?_⟩
  intro N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- Pointwise 3-way upper bound
  have hpt : ∀ m n : ℕ,
      |C m n| ≤
        (if n < m + L ∧ m < n + L then B else 0) +
        (if m + L ≤ n then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n) else 0) +
        (if n + L ≤ m then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ m) else 0) := by
    intro m n
    have ht1 : 0 ≤ (if n < m + L ∧ m < n + L then B else 0) := by
      split_ifs <;> linarith
    have ht2 : 0 ≤ (if m + L ≤ n then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n) else 0) := by
      split_ifs <;> positivity
    have ht3 : 0 ≤ (if n + L ≤ m then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ m) else 0) := by
      split_ifs <;> positivity
    by_cases h1 : m + L ≤ n
    · have hle := hoff_upper m n h1
      simp only [h1, ite_true]
      linarith
    · by_cases h2 : n + L ≤ m
      · have hle := hoff_lower m n h2
        simp only [h2, ite_true]
        linarith
      · have h3 : n < m + L ∧ m < n + L := ⟨by omega, by omega⟩
        have hle := hdiag m n
        simp only [h3, and_self, ite_true]
        linarith
  have hsum_split :
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, |C m n| ≤
        (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          if n < m + L ∧ m < n + L then B else 0) +
        (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          if m + L ≤ n then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n) else 0) +
        (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          if n + L ≤ m then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ m) else 0) := by
    calc
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, |C m n|
        ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            ((if n < m + L ∧ m < n + L then B else 0) +
             (if m + L ≤ n then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n) else 0) +
             (if n + L ≤ m then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ m) else 0)) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hpt m n
      _ = _ := by
          simp only [Finset.sum_add_distrib]
  -- Bound 1: near-diagonal sum ≤ N * (2 * L * B)
  have hbound1 :
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (if n < m + L ∧ m < n + L then B else 0) ≤ (N : ℝ) * (2 * (L : ℝ) * B) := by
    calc
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if n < m + L ∧ m < n + L then B else 0)
        ≤ ∑ _m ∈ Finset.range N, (2 * (L : ℝ) * B) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hsub : (Finset.range N).filter (fun n => n < m + L ∧ m < n + L) ⊆
              Finset.Ico (m + 1 - L) (m + L) := by
            intro n hn
            rcases (Finset.mem_filter.mp hn).2 with ⟨h1, h2⟩
            exact Finset.mem_Ico.mpr ⟨by omega, h1⟩
          have hcard : ((Finset.range N).filter (fun n => n < m + L ∧ m < n + L)).card ≤ 2 * L := by
            calc
              ((Finset.range N).filter (fun n => n < m + L ∧ m < n + L)).card
                ≤ (Finset.Ico (m + 1 - L) (m + L)).card := Finset.card_le_card hsub
              _ = (m + L) - (m + 1 - L) := Nat.card_Ico _ _
              _ ≤ 2 * L := by omega
          have hcard_r :
              (((Finset.range N).filter (fun n => n < m + L ∧ m < n + L)).card : ℝ) ≤
                2 * (L : ℝ) := by
            exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcard_r hB
      _ = (N : ℝ) * (2 * (L : ℝ) * B) := by simp
  -- Bound 2: upper off-diagonal sum ≤ B * S
  have hbound2 :
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (if m + L ≤ n then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n) else 0) ≤
        B * S := by
    rw [Finset.sum_comm]
    calc
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (if m + L ≤ n then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n) else 0)
        ≤ ∑ n ∈ Finset.range N, B * (((n + 1 : ℝ) ^ (2 * d + 1)) * r ^ n) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [← Finset.sum_filter]
          have hsub : (Finset.range N).filter (fun m => m + L ≤ n) ⊆ Finset.range (n + 1) := by
            intro m hm
            have hm' : m + L ≤ n := (Finset.mem_filter.mp hm).2
            exact Finset.mem_range.mpr (by omega)
          calc
            ∑ m ∈ (Finset.range N).filter (fun m => m + L ≤ n),
                B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n)
              ≤ ∑ m ∈ (Finset.range N).filter (fun m => m + L ≤ n),
                  B * ((n + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hm' : m + L ≤ n := (Finset.mem_filter.mp hm).2
                have hmn : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n + 1)
                have hpow : (m + 1 : ℝ) ^ d ≤ (n + 1 : ℝ) ^ d :=
                  pow_le_pow_left₀ (by positivity) hmn d
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)) hB
            _ ≤ ∑ _m ∈ Finset.range (n + 1),
                  B * ((n + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ n) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = B * (((n + 1 : ℝ) ^ (2 * d + 1)) * r ^ n) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
                have hexp : (n + 1 : ℝ) ^ (2 * d + 1) =
                    (n + 1 : ℝ) * ((n + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d) := by
                  rw [pow_succ, two_mul, pow_add]
                  ring
                rw [hexp]
                ring
      _ = B * ∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ (2 * d + 1)) * r ^ n := by
          rw [Finset.mul_sum]
      _ ≤ B * S := by
          refine mul_le_mul_of_nonneg_left ?_ hB
          exact hsumm.sum_le_tsum (Finset.range N) fun k _ => by positivity
  -- Bound 3: lower off-diagonal sum ≤ B * S
  have hbound3 :
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (if n + L ≤ m then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ m) else 0) ≤
        B * S := by
    calc
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if n + L ≤ m then B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ m) else 0)
        ≤ ∑ m ∈ Finset.range N, B * (((m + 1 : ℝ) ^ (2 * d + 1)) * r ^ m) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← Finset.sum_filter]
          have hsub : (Finset.range N).filter (fun n => n + L ≤ m) ⊆ Finset.range (m + 1) := by
            intro n hn
            have hn' : n + L ≤ m := (Finset.mem_filter.mp hn).2
            exact Finset.mem_range.mpr (by omega)
          calc
            ∑ n ∈ (Finset.range N).filter (fun n => n + L ≤ m),
                B * ((m + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ d * r ^ m)
              ≤ ∑ n ∈ (Finset.range N).filter (fun n => n + L ≤ m),
                  B * ((m + 1 : ℝ) ^ d * (m + 1 : ℝ) ^ d * r ^ m) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hn' : n + L ≤ m := (Finset.mem_filter.mp hn).2
                have hnm : (n + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ m + 1)
                have hpow : (n + 1 : ℝ) ^ d ≤ (m + 1 : ℝ) ^ d :=
                  pow_le_pow_left₀ (by positivity) hnm d
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) hB
            _ ≤ ∑ _n ∈ Finset.range (m + 1),
                  B * ((m + 1 : ℝ) ^ d * (m + 1 : ℝ) ^ d * r ^ m) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = B * (((m + 1 : ℝ) ^ (2 * d + 1)) * r ^ m) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
                have hexp : (m + 1 : ℝ) ^ (2 * d + 1) =
                    (m + 1 : ℝ) * ((m + 1 : ℝ) ^ d * (m + 1 : ℝ) ^ d) := by
                  rw [pow_succ, two_mul, pow_add]
                  ring
                rw [hexp]
                ring
      _ = B * ∑ m ∈ Finset.range N, ((m + 1 : ℝ) ^ (2 * d + 1)) * r ^ m := by
          rw [Finset.mul_sum]
      _ ≤ B * S := by
          refine mul_le_mul_of_nonneg_left ?_ hB
          exact hsumm.sum_le_tsum (Finset.range N) fun k _ => by positivity
  -- Combine all three bounds and divide by N ^ 2
  have htotal :
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, |C m n| ≤
        (N : ℝ) * (2 * (L : ℝ) * B + 2 * B * S) := by
    have h2BS : 0 ≤ 2 * B * S := by positivity
    have hmul : 2 * B * S ≤ (N : ℝ) * (2 * B * S) := le_mul_of_one_le_left h2BS hN_ge1
    linarith
  calc
    (1 / (N : ℝ) ^ 2) * ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, |C m n|
      ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * (2 * (L : ℝ) * B + 2 * B * S)) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = (2 * (L : ℝ) * B + 2 * B * S) / (N : ℝ) := by
        field_simp [hN_pos.ne']

end PadicNonlinearFourier.UltrametricDEL
