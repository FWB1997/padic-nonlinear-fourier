import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Ultrametric Linearization and Quadratic-Curving Ball Subdivision

This module formalizes the three core ultrametric linearization mechanisms used in the
non-Archimedean nonlinear Fourier analysis framework over an arbitrary ultrametric normed
field `K`:

1. **Exact $N=1$ Ultrametric Local Similitude** (`ultrametric_exact_similitude` and its
   power-series instantiation `powerSeries_ultrametric_exact_similitude`):
   when the nonlinear remainder of a map `g : K → K` on a closed ball has Lipschitz constant
   strictly less than `‖a₁‖`, the map is an *exact* similitude `‖g x - g y‖ = ‖a₁‖ * ‖x - y‖`.
2. **Exact Zero-Remainder Character Linearization** (`ultrametric_character_zero_remainder`,
   `ultrametric_character_merged_block_factorization`, `ultrametric_character_valuation_insensitive`):
   for an additive character `ψ : AddChar K ℂ` trivial on the unit ball `{z | ‖z‖ ≤ 1}`,
   any error term whose product with the frequency `ξ` has norm `≤ 1` drops out identically.
3. **Quadratic-Curving Ball Subdivision and Affine Subfield-Line Pullback**
   (`quadratic_curving_absorption`, `quadratic_curving_affine_line_pullback`,
   `quadratic_curving_error_of_powerSeries`, `powerSeries_quadratic_curving_affine_line_pullback`):
   on a ball of radius `ρ` with `M₂ * ρ ^ 2 ≤ ε`, membership in the `ε`-neighborhood of a
   multiplicative coset `u • F` of an additive subgroup `F : AddSubgroup K` is invariant under
   replacing a quadratically curving map `R` by its tangent affine map, pulling back exactly to
   an `(ε / ‖c₁‖)`-neighborhood of a straight affine `F`-line.
-/

namespace PadicNonlinearFourier.UltrametricLinearization

variable {K : Type*} [NormedField K]

/-! ### 1. Exact $N=1$ Ultrametric Local Similitude -/

/-- **Exact $N=1$ Ultrametric Local Similitude Theorem**:
if the nonlinear remainder `R x := g x - (g x₀ + a₁ * (x - x₀))` satisfies a Lipschitz bound
`‖R x - R y‖ ≤ θ * ‖a₁‖ * ‖x - y‖` with `θ < 1` on `Metric.closedBall x₀ r`, then `g` is an
exact similitude of factor `‖a₁‖` on that ball. -/
theorem ultrametric_exact_similitude [IsUltrametricDist K]
    {g : K → K} {x₀ a₁ : K} {r θ : ℝ}
    (_hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hR : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      ‖(g x - (g x₀ + a₁ * (x - x₀))) - (g y - (g x₀ + a₁ * (y - x₀)))‖ ≤
        θ * ‖a₁‖ * ‖x - y‖) :
    ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      ‖g x - g y‖ = ‖a₁‖ * ‖x - y‖ := by
  intro x hx y hy
  have hdiff :
      g x - g y =
        a₁ * (x - y) +
          ((g x - (g x₀ + a₁ * (x - x₀))) - (g y - (g x₀ + a₁ * (y - x₀)))) := by
    ring
  have hbound := hR x hx y hy
  by_cases hzero : ‖a₁‖ * ‖x - y‖ = 0
  · have hRzero :
        (g x - (g x₀ + a₁ * (x - x₀))) - (g y - (g x₀ + a₁ * (y - x₀))) = 0 := by
      have hle :
          ‖(g x - (g x₀ + a₁ * (x - x₀))) - (g y - (g x₀ + a₁ * (y - x₀)))‖ ≤ 0 := by
        simpa [mul_assoc, hzero] using hbound
      exact norm_le_zero_iff.mp hle
    have ha_zero : a₁ * (x - y) = 0 := by
      rw [← norm_eq_zero, norm_mul, hzero]
    rw [hdiff, hRzero, ha_zero, add_zero, norm_zero, hzero]
  · have hpos : 0 < ‖a₁‖ * ‖x - y‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg a₁) (norm_nonneg (x - y))) (Ne.symm hzero)
    have hlt :
        ‖(g x - (g x₀ + a₁ * (x - x₀))) - (g y - (g x₀ + a₁ * (y - x₀)))‖ <
          ‖a₁ * (x - y)‖ := by
      calc
        ‖(g x - (g x₀ + a₁ * (x - x₀))) - (g y - (g x₀ + a₁ * (y - x₀)))‖
            ≤ θ * (‖a₁‖ * ‖x - y‖) := by simpa [mul_assoc] using hbound
        _ < 1 * (‖a₁‖ * ‖x - y‖) := mul_lt_mul_of_pos_right hθ₁ hpos
        _ = ‖a₁ * (x - y)‖ := by rw [one_mul, norm_mul]
    rw [hdiff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
      max_eq_left (le_of_lt hlt), norm_mul]

/-- Evaluation of a formal power series `∑' k, a k * (x - x₀) ^ k` centered at `x₀`. -/
noncomputable def evalPS (a : ℕ → K) (x₀ x : K) : K :=
  ∑' k, a k * (x - x₀) ^ k

/-- Evaluating a power series at its center `x₀` yields its constant term `a 0`. -/
lemma evalPS_self (a : ℕ → K) (x₀ : K) : evalPS a x₀ x₀ = a 0 := by
  unfold evalPS
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Peeling off the constant and linear terms of a convergent power series. -/
lemma evalPS_sub_linear_eq_tsum {a : ℕ → K} {x₀ x : K}
    (hs : Summable (fun k => a k * (x - x₀) ^ k)) :
    evalPS a x₀ x - (a 0 + a 1 * (x - x₀)) = ∑' k, a (k + 2) * (x - x₀) ^ (k + 2) := by
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [pow_zero, mul_one, pow_one] at hsplit
  unfold evalPS
  rw [← hsplit]
  ring

/-- Ultrametric difference-of-powers estimate: on a ball of radius `r`,
`‖u ^ n - v ^ n‖ ≤ ‖u - v‖ * r ^ (n - 1)`. -/
lemma norm_pow_sub_pow_le [IsUltrametricDist K] {u v : K} {r : ℝ} (hr : 0 ≤ r)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (n : ℕ) :
    ‖u ^ n - v ^ n‖ ≤ ‖u - v‖ * r ^ (n - 1) := by
  rw [← geom_sum₂_mul u v n, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (u - v))
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr (n - 1)) ?_
  intro j hj
  have hjle : j ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  calc
    ‖u ^ j * v ^ (n - 1 - j)‖
        = ‖u‖ ^ j * ‖v‖ ^ (n - 1 - j) := by rw [norm_mul, norm_pow, norm_pow]
    _ ≤ r ^ j * r ^ (n - 1 - j) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg u) hu j)
          (pow_le_pow_left₀ (norm_nonneg v) hv (n - 1 - j))
          (pow_nonneg (norm_nonneg v) _) (pow_nonneg hr _)
    _ = r ^ (j + (n - 1 - j)) := (pow_add r j (n - 1 - j)).symm
    _ = r ^ (n - 1) := by rw [Nat.add_sub_cancel' hjle]

/-- **Power-Series Instantiation of the Exact $N=1$ Ultrametric Local Similitude Theorem**:
if a power series `evalPS a x₀` converges on `Metric.closedBall x₀ r` and its higher-order
terms satisfy `‖a k‖ * r ^ (k - 1) ≤ θ * ‖a 1‖` for all `k ≥ 2` with `0 ≤ θ < 1`, then
`evalPS a x₀` is an exact similitude of factor `‖a 1‖` on `Metric.closedBall x₀ r`. -/
theorem powerSeries_ultrametric_exact_similitude [IsUltrametricDist K]
    {a : ℕ → K} {x₀ : K} {r θ : ℝ}
    (hr : 0 ≤ r) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hdom : ∀ k ≥ 2, ‖a k‖ * r ^ (k - 1) ≤ θ * ‖a 1‖)
    (hsumm : ∀ z ∈ Metric.closedBall (0 : K) r, Summable (fun k => a k * z ^ k)) :
    ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      ‖evalPS a x₀ x - evalPS a x₀ y‖ = ‖a 1‖ * ‖x - y‖ := by
  refine ultrametric_exact_similitude hθ₀ hθ₁ ?_
  intro x hx y hy
  have hx' : x - x₀ ∈ Metric.closedBall (0 : K) r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy' : y - x₀ ∈ Metric.closedBall (0 : K) r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hsx : Summable (fun k => a k * (x - x₀) ^ k) := hsumm (x - x₀) hx'
  have hsy : Summable (fun k => a k * (y - x₀) ^ k) := hsumm (y - x₀) hy'
  rw [evalPS_self, evalPS_sub_linear_eq_tsum hsx, evalPS_sub_linear_eq_tsum hsy]
  have hsx₂ : Summable (fun k => a (k + 2) * (x - x₀) ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr hsx
  have hsy₂ : Summable (fun k => a (k + 2) * (y - x₀) ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr hsy
  rw [← hsx₂.tsum_sub hsy₂]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
  have hsub :
      a (k + 2) * (x - x₀) ^ (k + 2) - a (k + 2) * (y - x₀) ^ (k + 2) =
        a (k + 2) * ((x - x₀) ^ (k + 2) - (y - x₀) ^ (k + 2)) := by
    ring
  rw [hsub, norm_mul]
  have hux : ‖x - x₀‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have huy : ‖y - x₀‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hpow :
      ‖(x - x₀) ^ (k + 2) - (y - x₀) ^ (k + 2)‖ ≤ ‖x - y‖ * r ^ (k + 2 - 1) := by
    simpa [sub_sub_sub_cancel_right] using norm_pow_sub_pow_le hr hux huy (k + 2)
  calc
    ‖a (k + 2)‖ * ‖(x - x₀) ^ (k + 2) - (y - x₀) ^ (k + 2)‖
        ≤ ‖a (k + 2)‖ * (‖x - y‖ * r ^ (k + 2 - 1)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = (‖a (k + 2)‖ * r ^ (k + 2 - 1)) * ‖x - y‖ := by ring
    _ ≤ (θ * ‖a 1‖) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (hdom (k + 2) (Nat.le_add_left 2 k)) (norm_nonneg _)
    _ = θ * ‖a 1‖ * ‖x - y‖ := rfl

/-! ### 2. Exact Zero-Remainder Character Linearization -/

/-- **Exact Zero-Remainder Character Linearization**:
if `ψ : AddChar K ℂ` is trivial on the unit ball `{z | ‖z‖ ≤ 1}` and the scaled remainder
`ξ * (g_x - (g_x₀ + a₁ * (x - x₀)))` lies in the unit ball, then `ψ (ξ * g_x)` factorizes
exactly into its constant and linear parts with zero phase error. -/
theorem ultrametric_character_zero_remainder
    (ψ : AddChar K ℂ) (hψ_unit : ∀ z : K, ‖z‖ ≤ 1 → ψ z = 1)
    (ξ g_x g_x₀ a₁ x x₀ : K)
    (hrem : ‖ξ * (g_x - (g_x₀ + a₁ * (x - x₀)))‖ ≤ 1) :
    ψ (ξ * g_x) = ψ (ξ * g_x₀) * ψ (ξ * a₁ * (x - x₀)) := by
  have hdecomp :
      ξ * g_x = (ξ * g_x₀ + ξ * a₁ * (x - x₀)) + ξ * (g_x - (g_x₀ + a₁ * (x - x₀))) := by
    ring
  rw [hdecomp, ψ.map_add_eq_mul, ψ.map_add_eq_mul, hψ_unit _ hrem, mul_one]

/-- **Exact Merged-Block Character Factorization**:
in a merged block, any additive remainder `E_rem` with `‖ξ * E_rem‖ ≤ 1` drops out identically
from the character evaluation `ψ (ξ * (c₀ + X * (z - z₀) + E_rem))`. -/
theorem ultrametric_character_merged_block_factorization
    (ψ : AddChar K ℂ) (hψ_unit : ∀ z : K, ‖z‖ ≤ 1 → ψ z = 1)
    (ξ c₀ X z z₀ E_rem : K)
    (hrem : ‖ξ * E_rem‖ ≤ 1) :
    ψ (ξ * (c₀ + X * (z - z₀) + E_rem)) = ψ (ξ * c₀) * ψ (ξ * X * (z - z₀)) := by
  have hdecomp :
      ξ * (c₀ + X * (z - z₀) + E_rem) = (ξ * c₀ + ξ * X * (z - z₀)) + ξ * E_rem := by
    ring
  rw [hdecomp, ψ.map_add_eq_mul, ψ.map_add_eq_mul, hψ_unit _ hrem, mul_one]

/-- **Exact Valuation-Insensitivity of Character Evaluation**:
if two slopes `X, X' : K` satisfy `‖ξ * (X - X') * (z - z₀)‖ ≤ 1`, then their linear phase
characters agree identically. -/
theorem ultrametric_character_valuation_insensitive
    (ψ : AddChar K ℂ) (hψ_unit : ∀ z : K, ‖z‖ ≤ 1 → ψ z = 1)
    (ξ X X' z z₀ : K)
    (hdiff : ‖ξ * (X - X') * (z - z₀)‖ ≤ 1) :
    ψ (ξ * X * (z - z₀)) = ψ (ξ * X' * (z - z₀)) := by
  have hdecomp :
      ξ * X * (z - z₀) = ξ * X' * (z - z₀) + ξ * (X - X') * (z - z₀) := by
    ring
  rw [hdecomp, ψ.map_add_eq_mul, hψ_unit _ hdiff, mul_one]

/-- Combined merged-block factorization with slope replacement under unit-ball bounds. -/
theorem ultrametric_character_merged_block_approx
    (ψ : AddChar K ℂ) (hψ_unit : ∀ z : K, ‖z‖ ≤ 1 → ψ z = 1)
    (ξ c₀ X X' z z₀ E_rem : K)
    (hrem : ‖ξ * E_rem‖ ≤ 1)
    (hdiff : ‖ξ * (X - X') * (z - z₀)‖ ≤ 1) :
    ψ (ξ * (c₀ + X * (z - z₀) + E_rem)) = ψ (ξ * c₀) * ψ (ξ * X' * (z - z₀)) := by
  rw [ultrametric_character_merged_block_factorization ψ hψ_unit ξ c₀ X z z₀ E_rem hrem,
    ultrametric_character_valuation_insensitive ψ hψ_unit ξ X X' z z₀ hdiff]

/-! ### 3. Quadratic-Curving Ball Subdivision and Exact Affine Subfield-Line Pullback -/

/-- The `ε`-neighborhood of the multiplicative coset `u • F` of an additive subgroup `F ≤ K`. -/
def inCosetNbhd (F : AddSubgroup K) (u : K) (ε : ℝ) (z : K) : Prop :=
  ∃ t ∈ F, ‖z - u * t‖ ≤ ε

/-- **Quadratic-Curving Absorption**:
on a closed ball `Metric.closedBall y₀ ρ` with `M₂ * ρ ^ 2 ≤ ε`, the ultrametric triangle
inequality absorbs the quadratic remainder of `R` into the `ε`-neighborhood of `u • F`, so
`inCosetNbhd F u ε (R y)` holds if and only if it holds for the tangent affine map
`R y₀ + c₁ * (y - y₀)`. -/
theorem quadratic_curving_absorption [IsUltrametricDist K]
    (F : AddSubgroup K) (u : K) {ε M₂ ρ : ℝ}
    {R : K → K} {y₀ c₁ : K}
    (hM₂ : 0 ≤ M₂)
    (hquad : ∀ y ∈ Metric.closedBall y₀ ρ,
      ‖R y - (R y₀ + c₁ * (y - y₀))‖ ≤ M₂ * ‖y - y₀‖ ^ 2)
    (hscale : M₂ * ρ ^ 2 ≤ ε) :
    ∀ y ∈ Metric.closedBall y₀ ρ,
      inCosetNbhd F u ε (R y) ↔ inCosetNbhd F u ε (R y₀ + c₁ * (y - y₀)) := by
  intro y hy
  have hy_norm : ‖y - y₀‖ ≤ ρ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have herr : ‖R y - (R y₀ + c₁ * (y - y₀))‖ ≤ ε :=
    calc
      ‖R y - (R y₀ + c₁ * (y - y₀))‖
          ≤ M₂ * ‖y - y₀‖ ^ 2 := hquad y hy
      _ ≤ M₂ * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2) hM₂
      _ ≤ ε := hscale
  constructor
  · rintro ⟨t, ht, hdist⟩
    refine ⟨t, ht, ?_⟩
    have hsplit :
        (R y₀ + c₁ * (y - y₀)) - u * t =
          (R y - u * t) + -(R y - (R y₀ + c₁ * (y - y₀))) := by
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdist ?_)
    rw [norm_neg]
    exact herr
  · rintro ⟨t, ht, hdist⟩
    refine ⟨t, ht, ?_⟩
    have hsplit :
        R y - u * t =
          (R y - (R y₀ + c₁ * (y - y₀))) + ((R y₀ + c₁ * (y - y₀)) - u * t) := by
      ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le herr hdist)

/-- **Exact Affine Subfield-Line Pullback**:
under the quadratic-curving subdivision scale `M₂ * ρ ^ 2 ≤ ε` and nonvanishing slope `c₁ ≠ 0`,
the curved coset neighborhood condition `inCosetNbhd F u ε (R y)` on `Metric.closedBall y₀ ρ`
pulls back *exactly* to membership in the `(ε / ‖c₁‖)`-neighborhood of the straight affine
`F`-line `t ↦ (y₀ - c₁⁻¹ * R y₀) + (c₁⁻¹ * u) * t`. -/
theorem quadratic_curving_affine_line_pullback [IsUltrametricDist K]
    (F : AddSubgroup K) (u : K) {ε M₂ ρ : ℝ}
    {R : K → K} {y₀ c₁ : K}
    (hM₂ : 0 ≤ M₂)
    (hquad : ∀ y ∈ Metric.closedBall y₀ ρ,
      ‖R y - (R y₀ + c₁ * (y - y₀))‖ ≤ M₂ * ‖y - y₀‖ ^ 2)
    (hscale : M₂ * ρ ^ 2 ≤ ε)
    (hc₁ : c₁ ≠ 0) :
    ∀ y ∈ Metric.closedBall y₀ ρ,
      inCosetNbhd F u ε (R y) ↔
        ∃ t ∈ F, ‖y - ((y₀ - c₁⁻¹ * R y₀) + (c₁⁻¹ * u) * t)‖ ≤ ε / ‖c₁‖ := by
  intro y hy
  rw [quadratic_curving_absorption F u hM₂ hquad hscale y hy]
  have hc₁_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁
  refine exists_congr fun t => and_congr_right fun _ => ?_
  have hfactor :
      (R y₀ + c₁ * (y - y₀)) - u * t =
        c₁ * (y - ((y₀ - c₁⁻¹ * R y₀) + (c₁⁻¹ * u) * t)) := by
    field_simp [hc₁]
    ring
  rw [hfactor, norm_mul, le_div_iff₀' hc₁_pos]

/-- **Quadratic Error Bound for Convergent Power Series**:
if `evalPS b y₀` converges on `Metric.closedBall y₀ ρ` and `‖b k‖ * ρ ^ (k - 2) ≤ M₂` for all
`k ≥ 2`, then its Taylor remainder satisfies the exact ultrametric quadratic bound
`‖evalPS b y₀ y - (b 0 + b 1 * (y - y₀))‖ ≤ M₂ * ‖y - y₀‖ ^ 2` throughout the ball. -/
theorem quadratic_curving_error_of_powerSeries [IsUltrametricDist K]
    {b : ℕ → K} {y₀ : K} {M₂ ρ : ℝ}
    (hb : ∀ k ≥ 2, ‖b k‖ * ρ ^ (k - 2) ≤ M₂)
    (hsumm : ∀ z ∈ Metric.closedBall (0 : K) ρ, Summable (fun k => b k * z ^ k)) :
    ∀ y ∈ Metric.closedBall y₀ ρ,
      ‖evalPS b y₀ y - (b 0 + b 1 * (y - y₀))‖ ≤ M₂ * ‖y - y₀‖ ^ 2 := by
  intro y hy
  have hy' : y - y₀ ∈ Metric.closedBall (0 : K) ρ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hy_norm : ‖y - y₀‖ ≤ ρ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  rw [evalPS_sub_linear_eq_tsum (hsumm (y - y₀) hy')]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
  have hbk : ‖b (k + 2)‖ * ρ ^ k ≤ M₂ := by
    simpa using hb (k + 2) (Nat.le_add_left 2 k)
  calc
    ‖b (k + 2) * (y - y₀) ^ (k + 2)‖
        = ‖b (k + 2)‖ * ‖y - y₀‖ ^ (k + 2) := by rw [norm_mul, norm_pow]
    _ = (‖b (k + 2)‖ * ‖y - y₀‖ ^ k) * ‖y - y₀‖ ^ 2 := by rw [pow_add]; ring
    _ ≤ (‖b (k + 2)‖ * ρ ^ k) * ‖y - y₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hy_norm k) (norm_nonneg _))
          (sq_nonneg _)
    _ ≤ M₂ * ‖y - y₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hbk (sq_nonneg _)

/-- **Power-Series Instantiation of Affine Subfield-Line Pullback**:
for any convergent power series `evalPS b y₀` on `Metric.closedBall y₀ ρ` with `b 1 ≠ 0`,
`∀ k ≥ 2, ‖b k‖ * ρ ^ (k - 2) ≤ M₂`, and `M₂ * ρ ^ 2 ≤ ε`, membership in the `ε`-neighborhood
of `u • F` pulls back exactly to an `(ε / ‖b 1‖)`-neighborhood of a straight affine `F`-line. -/
theorem powerSeries_quadratic_curving_affine_line_pullback [IsUltrametricDist K]
    (F : AddSubgroup K) (u : K) {ε M₂ ρ : ℝ}
    {b : ℕ → K} {y₀ : K}
    (hb : ∀ k ≥ 2, ‖b k‖ * ρ ^ (k - 2) ≤ M₂)
    (hsumm : ∀ z ∈ Metric.closedBall (0 : K) ρ, Summable (fun k => b k * z ^ k))
    (hscale : M₂ * ρ ^ 2 ≤ ε)
    (hb₁ : b 1 ≠ 0) :
    ∀ y ∈ Metric.closedBall y₀ ρ,
      inCosetNbhd F u ε (evalPS b y₀ y) ↔
        ∃ t ∈ F, ‖y - ((y₀ - (b 1)⁻¹ * b 0) + ((b 1)⁻¹ * u) * t)‖ ≤ ε / ‖b 1‖ := by
  have hM₂ : 0 ≤ M₂ := by
    have h2 := hb 2 (le_refl 2)
    simp only [Nat.sub_self, pow_zero, mul_one] at h2
    exact (norm_nonneg (b 2)).trans h2
  have hquad : ∀ y ∈ Metric.closedBall y₀ ρ,
      ‖evalPS b y₀ y - (evalPS b y₀ y₀ + b 1 * (y - y₀))‖ ≤ M₂ * ‖y - y₀‖ ^ 2 := by
    intro y hy
    rw [evalPS_self]
    exact quadratic_curving_error_of_powerSeries hb hsumm y hy
  intro y hy
  simpa [evalPS_self] using
    quadratic_curving_affine_line_pullback F u hM₂ hquad hscale hb₁ y hy

end PadicNonlinearFourier.UltrametricLinearization
