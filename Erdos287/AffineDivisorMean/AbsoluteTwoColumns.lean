import Erdos287.AffineDivisorMean.AbsoluteProduct
import Erdos287.AffineDivisorMean.TwoColumns

/-! Two actual columns of absolute affine divisor factors, with their outer means. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

noncomputable def AffineColumn.absWeight {ι : Type*} (C : AffineColumn ι) (J : Finset ι)
    (n : ℕ) : ℝ := ∏ j ∈ J, (((((C.slope j : ℤ) * n + C.intercept j).natAbs).divisors.card : ℝ))

theorem AffineColumn.absWeight_nonneg {ι : Type*} (C : AffineColumn ι) (J : Finset ι) (n : ℕ) :
    0 ≤ C.absWeight J n := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem two_column_divisor_mean_abs {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (C : Bool → ℕ → ℕ → AffineColumn ι) (M L U D m H : ℕ)
    {X α V : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hL : 0 < L) (hV : 0 ≤ V) (hM : (M : ℝ) ≤ X) (hU : (U : ℝ) ≤ X)
    (hinterval : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U →
      (C b u s).support ⊆ Finset.Ioc (C b u s).lower ((C b u s).lower + (C b u s).length))
    (hdensity : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U → X ^ α ≤ (C b u s).length)
    (hlength : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U →
      ((C b u s).length : ℝ) ≤ 8 * V / s)
    (hslope : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U → ∀ j ∈ J,
      0 < (C b u s).slope j ∧
        ∃ c : ℕ, 0 < c ∧ c ≤ D ∧ (C b u s).slope j ∣ c * u * s)
    (hnonzero : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U →
      ∀ j ∈ J, ∀ n ∈ (C b u s).support, ((C b u s).slope j : ℤ) * n + (C b u s).intercept j ≠ 0)
    (hupper : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U →
      ∀ j ∈ J, ∀ n ∈ (C b u s).support,
        ((((C b u s).slope j : ℤ) * n + (C b u s).intercept j).natAbs : ℝ) ≤ X) :
    let t := (m * (H * J.card) + 1) * J.card
    let p := H + 2 * t
    let K := 2 * ((2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) *
      (1 + Real.log X) ^ (2 ^ (m * (H * J.card))))
    (∑ u ∈ Finset.Icc 1 M, ∑ s ∈ Finset.Icc L U,
      ∑ n₁ ∈ (C false u s).support, ∑ n₂ ∈ (C true u s).support,
        ((u.divisors.card : ℝ) * s.divisors.card * (C false u s).absWeight J n₁ * (C true u s).absWeight J n₂) ^ H) ≤
      (64 * V ^ 2 * K ^ 2 * (D : ℝ) ^ (2 * t)) *
        (((M : ℝ) * U) / (L : ℝ) ^ 2) * (1 + Real.log X) ^ (2 * 2 ^ p) := by
  dsimp only
  let t := (m * (H * J.card) + 1) * J.card
  let p := H + 2 * t
  let K := 2 * ((2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) *
    (1 + Real.log X) ^ (2 ^ (m * (H * J.card))))
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith : 1 ≤ X)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcolumn (b : Bool) (u s : ℕ) (hu : u ∈ Finset.Icc 1 M) (hs : s ∈ Finset.Icc L U) :
      (∑ n ∈ (C b u s).support, (C b u s).absWeight J n ^ H) ≤
        K * (8 * V / s) * ((D : ℝ) * u.divisors.card * s.divisors.card) ^ t := by
    have hup : 0 < u := (Finset.mem_Icc.mp hu).1
    have hsp : 0 < s := lt_of_lt_of_le hL (Finset.mem_Icc.mp hs).1
    have hh := affine_column_abs_moment_uniform J hJ (C b u s).slope (C b u s).intercept
      (fun j hj => (hslope b u s hu hs j hj).1) (C b u s).support (C b u s).lower (C b u s).length m H
      hX hα hα' hm (hinterval b u s hu hs) (hnonzero b u s hu hs) (hupper b u s hu hs)
      (hdensity b u s hu hs)
      (fun j hj => slope_divisor_cost _ D u s (hslope b u s hu hs j hj).1 hup hsp (hslope b u s hu hs j hj).2)
    have heq : (∑ n ∈ (C b u s).support, (C b u s).absWeight J n ^ H) =
        ∑ n ∈ (C b u s).support, ∏ j ∈ J,
          (((((C b u s).slope j : ℤ) * n + (C b u s).intercept j).natAbs).divisors.card : ℝ) ^ H := by
      simp only [AffineColumn.absWeight, Finset.prod_pow]
    rw [heq]
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlength b u s hu hs) hK) (by positivity))
  exact two_column_sum_of_column_bounds C (fun b u s n => (C b u s).absWeight J n) M L U D H t K hL hV
    (by linarith : 1 ≤ X) hM hU hK (fun b u s n => AffineColumn.absWeight_nonneg (C b u s) J n) hcolumn


end Erdos287.AffineDivisorMean
