import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.PrefixPoint
import Erdos287.ClassicalDI.TypeI.Smoothing.PrefixPhysical

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

def pointJointSharp (F : ℕ → ℂ) (U V : Finset ℕ)
    (α β : ℕ → ℂ) (L R X Y : ℝ) : ℂ :=
  ∑ v ∈ V, β v * ∑ u ∈ U, α u *
    (typeIRealSharp L R u * typeIRealSharp X Y ((u : ℝ) * v) : ℝ) *
      F (u * v)

def pointJointSmooth (F : ℕ → ℂ) (r : ℕ) (wM wX : ℝ)
    (U V : Finset ℕ) (α β : ℕ → ℂ) (L R X Y : ℝ) : ℂ :=
  ∑ v ∈ V, β v * ∑ u ∈ U, α u *
    (typeIJointCutoff r wM wX L R X Y u v : ℝ) * F (u * v)

theorem pointJointSharp_sub_smooth (F : ℕ → ℂ) (r : ℕ) (wM wX : ℝ)
    (U V : Finset ℕ) (α β : ℕ → ℂ) (L R X Y : ℝ) :
    pointJointSharp F U V α β L R X Y -
      pointJointSmooth F r wM wX U V α β L R X Y =
      ∑ v ∈ V, β v * ∑ u ∈ U, α u * (typeIJointError r wM wX L R X Y u v : ℂ) *
        F (u * v) := by
  simp only [pointJointSharp, pointJointSmooth, ← sum_sub_distrib, ← mul_sub,
    typeIJointError, Complex.ofReal_sub]
  apply sum_congr rfl
  intro v hv
  congr 1
  apply sum_congr rfl
  intro u hu
  ring

theorem pointJointSmoothing_error (F : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (r : ℕ) {wM wX : ℝ} (hwM : 0 < wM) (hwX : 0 < wX)
    (U V : Finset ℕ) (α β : ℕ → ℂ) (L R X Y C : ℝ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hV : ∀ v ∈ V, 0 < v)
    (hα : ∀ v ∈ V, ∀ u ∈ U, L < u → (u : ℝ) ≤ R →
      X < (u : ℝ) * v → (u : ℝ) * v ≤ Y → ‖α u‖ ≤ C)
    (hF : ∀ v ∈ V, ∀ u ∈ U, L < u → (u : ℝ) ≤ R →
      X < (u : ℝ) * v → (u : ℝ) * v ≤ Y → ‖F (u * v)‖ ≤ B) :
    ‖pointJointSharp F U V α β L R X Y -
      pointJointSmooth F r wM wX U V α β L R X Y‖ ≤
      C * B * ∑ v ∈ V, ‖β v‖ * (2 * wM + 2 * wX / v + 4) := by
  classical
  rw [pointJointSharp_sub_smooth]
  have hinner (v : ℕ) (hv : v ∈ V) :
      ‖∑ u ∈ U, α u * (typeIJointError r wM wX L R X Y u v : ℂ) *
        F (u * v)‖ ≤
        C * B * (2 * wM + 2 * wX / v + 4) := by
    calc
      _ ≤ ∑ u ∈ U, ‖α u * (typeIJointError r wM wX L R X Y u v : ℂ) *
          F (u * v)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ U, C * B * typeIJointError r wM wX L R X Y u v := by
        apply sum_le_sum
        intro u hu
        by_cases he : typeIJointError r wM wX L R X Y u v = 0
        · simp only [he, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero, le_refl]
        · have hI : L < (u : ℝ) ∧ (u : ℝ) ≤ R ∧ X < (u : ℝ) * v ∧ (u : ℝ) * v ≤ Y := by
            by_contra hn
            exact he (typeIJointError_zero_of_not_mem r hwM hwX hn)
          have hp := hF v hv u hu hI.1 hI.2.1 hI.2.2.1 hI.2.2.2
          have he0 := (typeIJointError_bounds r hwM hwX L R X Y u v).1
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he0]
          calc
            _ ≤ C * typeIJointError r wM wX L R X Y u v * B :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hα v hv u hu hI.1 hI.2.1 hI.2.2.1 hI.2.2.2) he0) hp
                (norm_nonneg _) (mul_nonneg hC he0)
            _ = _ := by ring
      _ = C * B * ∑ u ∈ U, typeIJointError r wM wX L R X Y u v := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (typeIJointError_sum_bound r hwM hwX hL hR hX hY
        (by exact_mod_cast hV v hv) U) (by positivity)
  calc
    _ ≤ ∑ v ∈ V, ‖β v * ∑ u ∈ U, α u * (typeIJointError r wM wX L R X Y u v : ℂ) *
        F (u * v)‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ V, ‖β v‖ * (C * B * (2 * wM + 2 * wX / v + 4)) := by
      apply sum_le_sum
      intro v hv
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hinner v hv) (norm_nonneg _)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      ring

end
end Erdos287.ClassicalDI.TypeI
