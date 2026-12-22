import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Formal Nonlinearity, Twisted Coboundary Rigidity, and Poincaré Commutator-Translation

This module formalizes the core algebraic and ultrametric rigidity results used in the
non-Archimedean nonlinear Fourier analysis framework:

1. The formal nonlinearity operator `N(f) = f'' * (f')⁻¹` on `PowerSeries K` and its
   twisted cocycle law under formal substitution (`nonlinearity_subst_cocycle`).
2. The exact characterization of vanishing nonlinearity in characteristic zero:
   `N(f) = 0` iff `f` is affine (`nonlinearity_eq_zero_iff_affine`).
3. The two-way equivalence between local affine conjugacy `h ∘ φ = b + a * h` (`a ≠ 0`)
   and the twisted coboundary equation `N(h) = N(φ) + (N(h) ∘ φ) * φ'`
   (`nonlinearity_affine_conjugacy_iff_coboundary`).
4. The Poincaré commutator-translation rigidity core over ultrametric fields of
   characteristic zero: an affine symmetry of a `λ`-equivariant map forces translation
   invariance by `T = (λ - 1) * c`, producing infinitely many preimages in the closed
   ball `closedBall 0 ‖T‖` (`commutatorMap_eq_translation`,
   `poincare_translation_invariance`, `poincare_nat_orbit_invariance`,
   `poincare_infinitely_many_preimages_in_ball`, `poincare_preimage_in_ball_infinite`).
-/

namespace PadicNonlinearFourier.TwistedCoboundary

section NonlinearityCocycle

variable {K : Type*} [Field K]

/-- The formal nonlinearity operator `N(f) = f'' * (f')⁻¹` on formal power series over a field. -/
noncomputable def nonlinearity (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.derivative (PowerSeries.derivative f) * (PowerSeries.derivative f)⁻¹

private lemma constantCoeff_ne_zero_of_isUnit {u : PowerSeries K} (hu : IsUnit u) :
    PowerSeries.constantCoeff u ≠ 0 :=
  isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hu)

/-- Substituting a series `g` with `HasSubst g` into `u` preserves the constant coefficient
over a field (since `g` has zero constant term). -/
theorem constantCoeff_subst_eq {u g : PowerSeries K} (hg : PowerSeries.HasSubst g) :
    PowerSeries.constantCoeff (u.subst g) = PowerSeries.constantCoeff u := by
  have hg0 : MvPowerSeries.constantCoeff g = 0 := IsNilpotent.eq_zero hg
  rw [PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg0 u]
  simp

/-- Over a field, `u.subst g` is a unit if and only if `u` is a unit whenever `HasSubst g`. -/
theorem isUnit_subst_iff {u g : PowerSeries K} (hg : PowerSeries.HasSubst g) :
    IsUnit (u.subst g) ↔ IsUnit u := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
    constantCoeff_subst_eq hg]

/-- Formal substitution commutes with inversion on unit power series over a field. -/
theorem subst_inv_of_isUnit {u g : PowerSeries K} (hg : PowerSeries.HasSubst g)
    (hu : IsUnit (u.subst g)) :
    u⁻¹.subst g = (u.subst g)⁻¹ := by
  have hu0 : PowerSeries.constantCoeff (u.subst g) ≠ 0 := constantCoeff_ne_zero_of_isUnit hu
  have hu_c : PowerSeries.constantCoeff u ≠ 0 := by
    rwa [← constantCoeff_subst_eq hg]
  refine (PowerSeries.eq_inv_iff_mul_eq_one hu0).mpr ?_
  rw [← PowerSeries.subst_mul hg, PowerSeries.inv_mul_cancel u hu_c,
    ← PowerSeries.coe_substAlgHom hg, map_one]

/-- Twisted cocycle identity for the formal nonlinearity operator under substitution:
`N(f ∘ g) = (N(f) ∘ g) * g' + N(g)`. -/
theorem nonlinearity_subst_cocycle {f g : PowerSeries K}
    (hg : PowerSeries.HasSubst g)
    (hf' : IsUnit ((PowerSeries.derivative f).subst g))
    (hg' : IsUnit (PowerSeries.derivative g)) :
    nonlinearity (f.subst g) =
      (nonlinearity f).subst g * PowerSeries.derivative g + nonlinearity g := by
  set df := PowerSeries.derivative f
  set d2f := PowerSeries.derivative df
  set dg := PowerSeries.derivative g
  set d2g := PowerSeries.derivative dg
  have hdf_mul : df.subst g * (df.subst g)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel (df.subst g) (constantCoeff_ne_zero_of_isUnit hf')
  have hdg_mul : dg * dg⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel dg (constantCoeff_ne_zero_of_isUnit hg')
  have h1 : PowerSeries.derivative (f.subst g) = df.subst g * dg :=
    PowerSeries.derivative_subst hg
  have h2 : PowerSeries.derivative (PowerSeries.derivative (f.subst g)) =
      df.subst g * d2g + dg * (d2f.subst g * dg) := by
    rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_subst hg]
  calc
    nonlinearity (f.subst g)
        = (df.subst g * d2g + dg * (d2f.subst g * dg)) * (df.subst g * dg)⁻¹ := by
          unfold nonlinearity
          rw [h2, h1]
    _ = (df.subst g * d2g + dg * (d2f.subst g * dg)) * (dg⁻¹ * (df.subst g)⁻¹) := by
          rw [PowerSeries.mul_inv_rev]
    _ = (df.subst g * (df.subst g)⁻¹) * (d2g * dg⁻¹) +
          (dg * dg⁻¹) * (d2f.subst g * (df.subst g)⁻¹ * dg) := by
          ring
    _ = d2g * dg⁻¹ + d2f.subst g * (df.subst g)⁻¹ * dg := by
          rw [hdf_mul, hdg_mul, one_mul, one_mul]
    _ = d2f.subst g * (df.subst g)⁻¹ * dg + d2g * dg⁻¹ := by
          rw [add_comm]
    _ = d2f.subst g * df⁻¹.subst g * dg + d2g * dg⁻¹ := by
          rw [subst_inv_of_isUnit hg hf']
    _ = (d2f * df⁻¹).subst g * dg + d2g * dg⁻¹ := by
          rw [PowerSeries.subst_mul hg]
    _ = (nonlinearity f).subst g * PowerSeries.derivative g + nonlinearity g := rfl

/-- Post-composition by a nondegenerate affine map leaves the formal nonlinearity invariant. -/
theorem nonlinearity_affine_postcomp {a b : K} (ha : a ≠ 0) (h : PowerSeries K) :
    nonlinearity (PowerSeries.C b + PowerSeries.C a * h) = nonlinearity h := by
  have hd1 : PowerSeries.derivative (PowerSeries.C b + PowerSeries.C a * h) =
      PowerSeries.C a * PowerSeries.derivative h := by
    rw [map_add, PowerSeries.derivative_C, zero_add, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
  have hd2 : PowerSeries.derivative (PowerSeries.derivative (PowerSeries.C b + PowerSeries.C a * h)) =
      PowerSeries.C a * PowerSeries.derivative (PowerSeries.derivative h) := by
    rw [hd1, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
  calc
    nonlinearity (PowerSeries.C b + PowerSeries.C a * h)
        = (PowerSeries.C a * PowerSeries.derivative (PowerSeries.derivative h)) *
            (PowerSeries.C a * PowerSeries.derivative h)⁻¹ := by
          unfold nonlinearity
          rw [hd2, hd1]
    _ = (PowerSeries.C a * PowerSeries.derivative (PowerSeries.derivative h)) *
          ((PowerSeries.derivative h)⁻¹ * PowerSeries.C a⁻¹) := by
          rw [PowerSeries.mul_inv_rev, PowerSeries.C_inv]
    _ = (PowerSeries.C a * PowerSeries.C a⁻¹) * nonlinearity h := by
          unfold nonlinearity
          ring
    _ = PowerSeries.C (a * a⁻¹) * nonlinearity h := by
          rw [← map_mul]
    _ = nonlinearity h := by
          rw [mul_inv_cancel₀ ha, map_one, one_mul]

end NonlinearityCocycle

section CharZeroRigidity

variable {K : Type*} [Field K] [CharZero K]

private lemma eq_of_derivative_eq_of_constantCoeff_eq {f g : PowerSeries K}
    (hd : PowerSeries.derivative f = PowerSeries.derivative g)
    (hc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  ext n
  cases n with
  | zero =>
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc
  | succ n =>
    have hcoeff : PowerSeries.coeff n (PowerSeries.derivative f) =
        PowerSeries.coeff n (PowerSeries.derivative g) := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hcoeff
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) hcoeff

private lemma derivative_eq_zero_iff_exists_C {g : PowerSeries K} :
    PowerSeries.derivative g = 0 ↔ ∃ c : K, g = PowerSeries.C c := by
  constructor
  · intro hg
    refine ⟨PowerSeries.constantCoeff g, eq_of_derivative_eq_of_constantCoeff_eq ?_ ?_⟩
    · rw [hg, PowerSeries.derivative_C]
    · simp
  · rintro ⟨c, rfl⟩
    exact PowerSeries.derivative_C

/-- In characteristic zero, a power series with invertible first derivative has vanishing
nonlinearity if and only if it is a nondegenerate affine linear function `b + a * X`. -/
theorem nonlinearity_eq_zero_iff_affine {f : PowerSeries K}
    (hf' : IsUnit (PowerSeries.derivative f)) :
    nonlinearity f = 0 ↔
      ∃ a b : K, a ≠ 0 ∧ f = PowerSeries.C b + PowerSeries.C a * PowerSeries.X := by
  constructor
  · intro hN
    have hdf_inv : (PowerSeries.derivative f)⁻¹ * PowerSeries.derivative f = 1 :=
      PowerSeries.inv_mul_cancel (PowerSeries.derivative f) (constantCoeff_ne_zero_of_isUnit hf')
    have hd2 : PowerSeries.derivative (PowerSeries.derivative f) = 0 := by
      calc
        PowerSeries.derivative (PowerSeries.derivative f)
            = PowerSeries.derivative (PowerSeries.derivative f) *
                ((PowerSeries.derivative f)⁻¹ * PowerSeries.derivative f) := by
              rw [hdf_inv, mul_one]
        _ = nonlinearity f * PowerSeries.derivative f := by
              unfold nonlinearity
              ring
        _ = 0 := by
              rw [hN, zero_mul]
    obtain ⟨a, ha_eq⟩ := derivative_eq_zero_iff_exists_C.mp hd2
    have ha0 : a ≠ 0 := by
      have hu : IsUnit (PowerSeries.C a) := ha_eq ▸ hf'
      simpa using constantCoeff_ne_zero_of_isUnit hu
    refine ⟨a, PowerSeries.constantCoeff f, ha0, ?_⟩
    apply eq_of_derivative_eq_of_constantCoeff_eq
    · rw [ha_eq, map_add, PowerSeries.derivative_C, zero_add, PowerSeries.derivative_C_mul_X]
    · simp
  · rintro ⟨a, b, _, rfl⟩
    unfold nonlinearity
    rw [map_add, PowerSeries.derivative_C, zero_add, PowerSeries.derivative_C_mul_X,
      PowerSeries.derivative_C, zero_mul]

/-- Twisted coboundary equivalence for local affine conjugacy:
`h ∘ φ = b + a * h` (for some `a ≠ 0`, `b`) if and only if `N(h)` solves the twisted
coboundary equation `N(h) = N(φ) + (N(h) ∘ φ) * φ'`. -/
theorem nonlinearity_affine_conjugacy_iff_coboundary {φ h : PowerSeries K}
    (hφ : PowerSeries.HasSubst φ)
    (hφ' : IsUnit (PowerSeries.derivative φ))
    (hh' : IsUnit (PowerSeries.derivative h)) :
    (∃ a b : K, a ≠ 0 ∧ h.subst φ = PowerSeries.C b + PowerSeries.C a * h) ↔
      nonlinearity h = nonlinearity φ + (nonlinearity h).subst φ * PowerSeries.derivative φ := by
  have hh'φ : IsUnit ((PowerSeries.derivative h).subst φ) := (isUnit_subst_iff hφ).mpr hh'
  have hcocycle : nonlinearity (h.subst φ) =
      (nonlinearity h).subst φ * PowerSeries.derivative φ + nonlinearity φ :=
    nonlinearity_subst_cocycle hφ hh'φ hφ'
  constructor
  · rintro ⟨a, b, ha, hconj⟩
    calc
      nonlinearity h = nonlinearity (PowerSeries.C b + PowerSeries.C a * h) :=
        (nonlinearity_affine_postcomp ha h).symm
      _ = nonlinearity (h.subst φ) := by rw [hconj]
      _ = (nonlinearity h).subst φ * PowerSeries.derivative φ + nonlinearity φ := hcocycle
      _ = nonlinearity φ + (nonlinearity h).subst φ * PowerSeries.derivative φ := add_comm _ _
  · intro hcob
    have hN : nonlinearity (h.subst φ) = nonlinearity h := by
      rw [hcocycle, add_comm, ← hcob]
    set u := PowerSeries.derivative (h.subst φ)
    set v := PowerSeries.derivative h
    have hu_unit : IsUnit u := by
      have : u = v.subst φ * PowerSeries.derivative φ := PowerSeries.derivative_subst hφ
      rw [this]
      exact hh'φ.mul hφ'
    have hu_inv : u⁻¹ * u = 1 :=
      PowerSeries.inv_mul_cancel u (constantCoeff_ne_zero_of_isUnit hu_unit)
    have hv_inv : v⁻¹ * v = 1 :=
      PowerSeries.inv_mul_cancel v (constantCoeff_ne_zero_of_isUnit hh')
    have hdu : PowerSeries.derivative u = (PowerSeries.derivative v * v⁻¹) * u := by
      calc
        PowerSeries.derivative u
            = PowerSeries.derivative u * (u⁻¹ * u) := by rw [hu_inv, mul_one]
        _ = (PowerSeries.derivative u * u⁻¹) * u := by ring
        _ = (PowerSeries.derivative v * v⁻¹) * u := by
              change nonlinearity (h.subst φ) * u = nonlinearity h * u
              rw [hN]
    have hquot : PowerSeries.derivative (u * v⁻¹) = 0 := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_inv', hdu]
      ring
    obtain ⟨a, ha_eq⟩ := derivative_eq_zero_iff_exists_C.mp hquot
    have ha0 : a ≠ 0 := by
      have hv_inv_unit : IsUnit v⁻¹ := by
        rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_inv, isUnit_iff_ne_zero]
        exact inv_ne_zero (constantCoeff_ne_zero_of_isUnit hh')
      have hCa_unit : IsUnit (PowerSeries.C a) := ha_eq ▸ hu_unit.mul hv_inv_unit
      simpa using constantCoeff_ne_zero_of_isUnit hCa_unit
    have hu_eq : u = PowerSeries.C a * v := by
      calc
        u = u * (v⁻¹ * v) := by rw [hv_inv, mul_one]
        _ = (u * v⁻¹) * v := by ring
        _ = PowerSeries.C a * v := by rw [ha_eq]
    refine ⟨a, PowerSeries.constantCoeff (h.subst φ) - a * PowerSeries.constantCoeff h, ha0, ?_⟩
    apply eq_of_derivative_eq_of_constantCoeff_eq
    · rw [map_add, PowerSeries.derivative_C, zero_add, Derivation.leibniz,
        PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
      exact hu_eq
    · simp

end CharZeroRigidity

section PoincareCommutator

section FieldCore

variable {K : Type*} [Field K]

/-- Affine transformation `w ↦ ζ * w + c`. -/
def affineMap (ζ c w : K) : K :=
  ζ * w + c

/-- Inverse affine transformation `w ↦ ζ⁻¹ * (w - c)`. -/
def affineInv (ζ c w : K) : K :=
  ζ⁻¹ * (w - c)

/-- The `λ`-conjugate of `affineMap ζ c`, namely `w ↦ λ * (ζ * (λ⁻¹ * w) + c)`. -/
def conjAffine (lam ζ c w : K) : K :=
  lam * affineMap ζ c (lam⁻¹ * w)

/-- The commutator `(λ ∘ A ∘ λ⁻¹) ∘ A⁻¹` of dilation by `λ` and the affine map `A(w) = ζ w + c`. -/
def commutatorMap (lam ζ c w : K) : K :=
  conjAffine lam ζ c (affineInv ζ c w)

/-- The commutator of dilation by `λ` and an affine map `w ↦ ζ w + c` is pure translation
by `(λ - 1) * c`. -/
theorem commutatorMap_eq_translation {lam ζ c : K} (hlam : lam ≠ 0) (hζ : ζ ≠ 0) :
    ∀ w : K, commutatorMap lam ζ c w = w + (lam - 1) * c := by
  intro w
  unfold commutatorMap conjAffine affineMap affineInv
  have h1 : lam * (ζ * (lam⁻¹ * (ζ⁻¹ * (w - c)))) = w - c := by
    calc
      lam * (ζ * (lam⁻¹ * (ζ⁻¹ * (w - c))))
          = (lam * lam⁻¹) * (ζ * ζ⁻¹) * (w - c) := by ring
      _ = w - c := by rw [mul_inv_cancel₀ hlam, mul_inv_cancel₀ hζ, one_mul, one_mul]
  rw [mul_add, h1]
  ring

/-- Any `λ`-equivariant map `Ψ` invariant under `w ↦ ζ * w + c` is automatically invariant
under translation by `(λ - 1) * c`. -/
theorem poincare_translation_invariance {β : Type*} {Ψ : K → β} {g : β → β} {lam ζ c : K}
    (hlam : lam ≠ 0) (hζ : ζ ≠ 0)
    (hΨ_equiv : ∀ w : K, Ψ (lam * w) = g (Ψ w))
    (hΨ_sym : ∀ w : K, Ψ (affineMap ζ c w) = Ψ w) :
    ∀ w : K, Ψ (w + (lam - 1) * c) = Ψ w := by
  intro w
  have hcomm : w + (lam - 1) * c = lam * affineMap ζ c (lam⁻¹ * affineInv ζ c w) :=
    (commutatorMap_eq_translation hlam hζ w).symm
  have hAinv : affineMap ζ c (affineInv ζ c w) = w := by
    unfold affineMap affineInv
    rw [mul_inv_cancel_left₀ hζ, sub_add_cancel]
  calc
    Ψ (w + (lam - 1) * c)
        = Ψ (lam * affineMap ζ c (lam⁻¹ * affineInv ζ c w)) := by rw [hcomm]
    _ = g (Ψ (affineMap ζ c (lam⁻¹ * affineInv ζ c w))) := hΨ_equiv _
    _ = g (Ψ (lam⁻¹ * affineInv ζ c w)) := by rw [hΨ_sym]
    _ = Ψ (lam * (lam⁻¹ * affineInv ζ c w)) := (hΨ_equiv _).symm
    _ = Ψ (affineInv ζ c w) := by rw [mul_inv_cancel_left₀ hlam]
    _ = Ψ (affineMap ζ c (affineInv ζ c w)) := (hΨ_sym _).symm
    _ = Ψ w := by rw [hAinv]

/-- Iterated translation invariance along the `ℕ`-orbit `w + n * ((λ - 1) * c)`. -/
theorem poincare_nat_orbit_invariance {β : Type*} {Ψ : K → β} {g : β → β} {lam ζ c : K}
    (hlam : lam ≠ 0) (hζ : ζ ≠ 0)
    (hΨ_equiv : ∀ w : K, Ψ (lam * w) = g (Ψ w))
    (hΨ_sym : ∀ w : K, Ψ (affineMap ζ c w) = Ψ w) :
    ∀ (w : K) (n : ℕ), Ψ (w + (n : K) * ((lam - 1) * c)) = Ψ w := by
  intro w n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hstep : w + ((n + 1 : ℕ) : K) * ((lam - 1) * c) =
        (w + (n : K) * ((lam - 1) * c)) + (lam - 1) * c := by
      push_cast
      ring
    rw [hstep, poincare_translation_invariance hlam hζ hΨ_equiv hΨ_sym, ih]

end FieldCore

section UltrametricRigidity

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

/-- Poincaré commutator-translation rigidity core over an ultrametric normed field of
characteristic zero: when `λ ∉ {0, 1}`, `ζ ≠ 0`, and `c ≠ 0`, the translation step
`T = (λ - 1) * c` is nonzero and the points `n * T` (`n : ℕ`) are pairwise distinct,
lie inside `Metric.closedBall 0 ‖T‖`, and all satisfy `Ψ (n * T) = Ψ 0`. -/
theorem poincare_infinitely_many_preimages_in_ball {β : Type*} {Ψ : K → β} {g : β → β}
    {lam ζ c : K}
    (hlam : lam ≠ 0) (hlam1 : lam ≠ 1) (hζ : ζ ≠ 0) (hc : c ≠ 0)
    (hΨ_equiv : ∀ w : K, Ψ (lam * w) = g (Ψ w))
    (hΨ_sym : ∀ w : K, Ψ (affineMap ζ c w) = Ψ w) :
    let T : K := (lam - 1) * c
    T ≠ 0 ∧
      Function.Injective (fun n : ℕ => (n : K) * T) ∧
      (∀ n : ℕ, (n : K) * T ∈ Metric.closedBall (0 : K) ‖T‖) ∧
      (∀ n : ℕ, Ψ ((n : K) * T) = Ψ 0) := by
  intro T
  have hT : T ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hlam1) hc
  refine ⟨hT, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Nat.cast_injective (mul_right_cancel₀ hT hmn)
  · intro n
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg T) (IsUltrametricDist.norm_natCast_le_one K n)
  · intro n
    simpa [T] using poincare_nat_orbit_invariance hlam hζ hΨ_equiv hΨ_sym 0 n

/-- Corollary: the preimage `{w ∈ Metric.closedBall 0 ‖(λ - 1) * c‖ | Ψ w = Ψ 0}` is infinite,
directly contradicting Weierstrass preparation for nonconstant analytic functions on the ball. -/
theorem poincare_preimage_in_ball_infinite {β : Type*} {Ψ : K → β} {g : β → β}
    {lam ζ c : K}
    (hlam : lam ≠ 0) (hlam1 : lam ≠ 1) (hζ : ζ ≠ 0) (hc : c ≠ 0)
    (hΨ_equiv : ∀ w : K, Ψ (lam * w) = g (Ψ w))
    (hΨ_sym : ∀ w : K, Ψ (affineMap ζ c w) = Ψ w) :
    Set.Infinite {w ∈ Metric.closedBall (0 : K) ‖(lam - 1) * c‖ | Ψ w = Ψ 0} := by
  obtain ⟨_, hinj, hball, hval⟩ :=
    poincare_infinitely_many_preimages_in_ball hlam hlam1 hζ hc hΨ_equiv hΨ_sym
  exact Set.infinite_of_injective_forall_mem hinj fun n => ⟨hball n, hval n⟩

end UltrametricRigidity

end PoincareCommutator

end PadicNonlinearFourier.TwistedCoboundary
