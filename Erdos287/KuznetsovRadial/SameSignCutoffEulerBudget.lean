import Erdos287.KuznetsovRadial.SameSignMellinCutoff
import Erdos287.KuznetsovRadial.SameSignPhysicalCutoff
import Erdos287.KuznetsovRadial.WeightedKDecay
import Erdos287.BesselTransform.KOperatorBudget

/-! A concrete cutoff-independent weighted six-Euler-derivative budget for the actual inverse source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff BigOperators

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

lemma abs_kCubicCoeff_global {V : ℝ} (hV : 0 ≤ V) (j : Fin 7) :
    |kCubicCoeff V j| ≤ 100 * (1 + V ^ 3) := by
  have h₃ : 0 ≤ V ^ 3 := pow_nonneg hV _
  have h₁ : V ≤ 1 + V ^ 3 := by
    rcases le_or_gt V 1 with h | h
    · linarith
    · have hh := pow_le_pow_right₀ h.le (by norm_num : (1 : ℕ) ≤ 3)
      simp only [pow_one] at hh
      linarith
  have h₂ : V ^ 2 ≤ 1 + V ^ 3 := by
    rcases le_or_gt V 1 with h | h
    · have hh : V ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hV h 2
      linarith
    · have hh := pow_le_pow_right₀ h.le (by norm_num : (2 : ℕ) ≤ 3)
      linarith
  fin_cases j <;> simp only [kCubicCoeff] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg V]

def cutoffCubicMajorant (F : SchwartzMap ℝ ℂ) (u : ℝ) : ℝ :=
  100 * (1 + Real.exp (6 * u)) * ∑ j : Fin 7, cutoffMellinMajorant F (j : ℕ) u

lemma cutoffCubicMajorant_nonneg (F : SchwartzMap ℝ ℂ) (u : ℝ) : 0 ≤ cutoffCubicMajorant F u := by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun j _ => cutoffMellinMajorant_nonneg F j u)

theorem norm_kTestOperator_cube_cutoffMellinSource_le (F : SchwartzMap ℝ ℂ) {R : ℝ}
    (hR : 1 ≤ R) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator (cutoffMellinSource F R))) u‖ ≤ cutoffCubicMajorant F u := by
  rw [kTestOperator_cube_coefficients (cutoffMellinSource_contDiff F R)]
  have hv : (Real.exp u ^ 2) ^ 3 = Real.exp (6 * u) := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1
  calc
    _ ≤ ∑ j : Fin 7, ‖(kCubicCoeff (Real.exp u ^ 2) j : ℂ) *
        iteratedDeriv (j : ℕ) (cutoffMellinSource F R) u‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 7, (100 * (1 + Real.exp (6 * u))) * cutoffMellinMajorant F j u := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb := abs_kCubicCoeff_global (sq_nonneg (Real.exp u)) j
      rw [hv] at hb
      exact mul_le_mul hb (norm_iteratedDeriv_cutoffMellinSource_le F hR j u) (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem integrable_weighted_cutoffCubicMajorant (F : SchwartzMap ℝ ℂ) :
    Integrable (fun u : ℝ => Real.exp (-u / 2) * cutoffCubicMajorant F u) := by
  have he (u : ℝ) : Real.exp (-u / 2) * cutoffCubicMajorant F u =
      100 * ((∑ j : Fin 7, Real.exp (((0 : ℝ) - 1 / 2) * u) * cutoffMellinMajorant F j u) +
        ∑ j : Fin 7, Real.exp (((6 : ℝ) - 1 / 2) * u) * cutoffMellinMajorant F j u) := by
    simp only [cutoffCubicMajorant, ← Finset.mul_sum]
    rw [show ((0 : ℝ) - 1 / 2) * u = -u / 2 by ring,
      show ((6 : ℝ) - 1 / 2) * u = -u / 2 + 6 * u by ring, Real.exp_add]
    ring
  simp_rw [he]
  have hi := ((integrable_finsetSum (Finset.univ : Finset (Fin 7))
    (fun j _ => integrable_weighted_cutoffMellinMajorant F 0 j)).add
    (integrable_finsetSum (Finset.univ : Finset (Fin 7))
      (fun j _ => integrable_weighted_cutoffMellinMajorant F 6 j))).const_mul 100
  simpa only [Pi.add_apply, Nat.cast_zero, Nat.cast_ofNat] using hi

def cutoffWeightedKBudget (F : SchwartzMap ℝ ℂ) : ℝ :=
  (∫ u : ℝ, Real.exp (-u / 2) * cutoffMellinMajorant F 0 u) +
    ∫ u : ℝ, Real.exp (-u / 2) * cutoffCubicMajorant F u

/-- Both weighted Euler masses in the genuine global K decay estimate have one fixed budget. -/
theorem cutoff_weighted_K_budget (F : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 1 ≤ R) :
    weightedKTestMass (cutoffMellinSource F R) +
      weightedKTestMass (kTestOperator (kTestOperator (kTestOperator (cutoffMellinSource F R)))) ≤
        cutoffWeightedKBudget F := by
  have hi0 : Integrable (fun u : ℝ => Real.exp (-u / 2) * cutoffMellinMajorant F 0 u) := by
    simpa only [Nat.cast_zero, zero_sub, neg_mul, one_div_mul_eq_div, neg_div] using
      integrable_weighted_cutoffMellinMajorant F 0 0
  have hi3 := integrable_weighted_cutoffCubicMajorant F
  have hpoint0 (u : ℝ) : Real.exp (-u / 2) * ‖cutoffMellinSource F R u‖ ≤
      Real.exp (-u / 2) * cutoffMellinMajorant F 0 u := by
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_cutoffMellinSource_le F hR 0 u) (Real.exp_pos _).le
  have hpoint3 (u : ℝ) : Real.exp (-u / 2) *
      ‖kTestOperator (kTestOperator (kTestOperator (cutoffMellinSource F R))) u‖ ≤
        Real.exp (-u / 2) * cutoffCubicMajorant F u :=
    mul_le_mul_of_nonneg_left (norm_kTestOperator_cube_cutoffMellinSource_le F hR u) (Real.exp_pos _).le
  have hc0 : Continuous (fun u : ℝ => Real.exp (-u / 2) * ‖cutoffMellinSource F R u‖) :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul (cutoffMellinSource_contDiff F R).continuous.norm
  have hc3 : Continuous (fun u : ℝ => Real.exp (-u / 2) *
      ‖kTestOperator (kTestOperator (kTestOperator (cutoffMellinSource F R))) u‖) :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).mul
      (kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth (cutoffMellinSource_contDiff F R)))).continuous.norm
  have hf0 := hi0.mono' hc0.aestronglyMeasurable (Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpoint0 u))
  have hf3 := hi3.mono' hc3.aestronglyMeasurable (Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpoint3 u))
  exact add_le_add (integral_mono hf0 hi0 hpoint0) (integral_mono hf3 hi3 hpoint3)

lemma cutoffVolterraSource_exp_eq_mellin {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (R u : ℝ) :
    cutoffVolterraSource g hY R (Real.exp u) =
      cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) R u := by
  simp only [cutoffVolterraSource, physicalLogCutoff, if_pos (Real.exp_pos u), Real.log_exp,
    sameSignVolterraSource_eq_mul_quotient, cutoffMellinSource, mellinLogSource]

end

end Erdos287.KuznetsovRadial
