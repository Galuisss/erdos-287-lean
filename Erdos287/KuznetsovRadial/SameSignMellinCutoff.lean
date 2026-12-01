import Erdos287.KuznetsovRadial.SameSignMellinJets
import Erdos287.KuznetsovRadial.WatsonCutoff

/-! Uniform genuine Mellin derivative majorants for the actual expanding logarithmic cutoff. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def mellinCutoffSchwartz : SchwartzMap ℝ ℂ :=
  watsonCutoff_hasCompactSupport.toSchwartzMap watsonCutoff_contDiff

def mellinCutoffDerivativeBudget (j : ℕ) : ℝ := SchwartzMap.seminorm ℂ 0 j mellinCutoffSchwartz

lemma norm_watsonCutoff_derivative_le (j : ℕ) (u : ℝ) :
    ‖iteratedDeriv j watsonCutoff u‖ ≤ mellinCutoffDerivativeBudget j := by
  have hh := SchwartzMap.le_seminorm' ℂ 0 j mellinCutoffSchwartz u
  have he : (mellinCutoffSchwartz : ℝ → ℂ) = watsonCutoff := rfl
  rw [he] at hh
  simpa only [pow_zero, one_mul, mellinCutoffDerivativeBudget] using hh

lemma norm_scaled_watsonCutoff_derivative_le {R : ℝ} (hR : 1 ≤ R) (j : ℕ) (u : ℝ) :
    ‖iteratedDeriv j (fun v : ℝ => watsonCutoff (v / R)) u‖ ≤ mellinCutoffDerivativeBudget j := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hfun : (fun v : ℝ => watsonCutoff (v / R)) = fun v : ℝ => watsonCutoff (R⁻¹ * v) := by
    funext v
    rw [div_eq_mul_inv, mul_comm v]
  have hs := congrFun (iteratedDeriv_comp_const_smul (n := j)
    (watsonCutoff_contDiff.of_le (by simp)) R⁻¹) u
  rw [hfun, hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (R⁻¹) ^ j)]
  have hi : R⁻¹ ≤ 1 := by simpa only [one_div, inv_one] using
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hR
  have hp : (R⁻¹) ^ j ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hR0.le) hi
  exact (mul_le_mul hp (norm_watsonCutoff_derivative_le j _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def cutoffMellinSource (F : SchwartzMap ℝ ℂ) (R u : ℝ) : ℂ :=
  watsonCutoff (u / R) * mellinLogSource F u

lemma cutoffMellinSource_contDiff (F : SchwartzMap ℝ ℂ) (R : ℝ) :
    ContDiff ℝ ∞ (cutoffMellinSource F R) := by
  convert! (watsonCutoff_contDiff.comp (contDiff_id.div_const R)).mul (mellinLogSource_contDiff F) using 1

lemma cutoffMellinSource_hasCompactSupport (F : SchwartzMap ℝ ℂ) {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (cutoffMellinSource F R) := by
  have hh := watsonCutoff_hasCompactSupport.comp_smul (inv_ne_zero hR)
  have hs : HasCompactSupport (fun u : ℝ => watsonCutoff (u / R)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hh
  exact hs.mul_right

def cutoffMellinMajorant (F : SchwartzMap ℝ ℂ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * mellinCutoffDerivativeBudget j *
    ‖mellinLogSource (mellinEulerJet F (n - j)) u‖

lemma cutoffMellinMajorant_nonneg (F : SchwartzMap ℝ ℂ) (n : ℕ) (u : ℝ) :
    0 ≤ cutoffMellinMajorant F n u := by
  unfold cutoffMellinMajorant mellinCutoffDerivativeBudget
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (norm_nonneg _))

/-- Actual Leibniz differentiation has a cutoff-independent finite Mellin-jet majorant. -/
theorem norm_iteratedDeriv_cutoffMellinSource_le (F : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 1 ≤ R)
    (n : ℕ) (u : ℝ) : ‖iteratedDeriv n (cutoffMellinSource F R) u‖ ≤ cutoffMellinMajorant F n u := by
  have hχ : ContDiff ℝ ∞ (fun v : ℝ => watsonCutoff (v / R)) :=
    watsonCutoff_contDiff.comp (contDiff_id.div_const R)
  have hF := mellinLogSource_contDiff F
  change ‖iteratedDeriv n ((fun v : ℝ => watsonCutoff (v / R)) * mellinLogSource F) u‖ ≤ _
  rw [iteratedDeriv_mul (hχ.of_le (by simp)).contDiffAt (hF.of_le (by simp)).contDiffAt]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul, norm_mul, Complex.norm_natCast, iteratedDeriv_mellinLogSource]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_scaled_watsonCutoff_derivative_le hR j u) (Nat.cast_nonneg _)) (norm_nonneg _)

theorem integrable_weighted_cutoffMellinMajorant (F : SchwartzMap ℝ ℂ) (m n : ℕ) :
    Integrable (fun u : ℝ => Real.exp (((m : ℝ) - 1 / 2) * u) * cutoffMellinMajorant F n u) := by
  have he (u : ℝ) : Real.exp (((m : ℝ) - 1 / 2) * u) * cutoffMellinMajorant F n u =
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * mellinCutoffDerivativeBudget j) *
        mellinMomentIntegrand (mellinEulerJet F (n - j)) m u := by
    rw [cutoffMellinMajorant, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold mellinMomentIntegrand
    ring
  simp_rw [he]
  exact integrable_finsetSum _ (fun j _ => (integrable_mellinMomentIntegrand (mellinEulerJet F (n - j)) m).const_mul _)

end

end Erdos287.KuznetsovRadial
