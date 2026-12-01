import Erdos287.KuznetsovRadial.SameSignWeightedKFifth
import Erdos287.KuznetsovRadial.CutoffFifthDecay

/-! Uniform fifth spectral decay for physical dilations of the actual compact inverse sources. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff BigOperators

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

lemma weighted_translate_eq (H : ℝ → ℝ) (b : ℝ) :
    (∫ u : ℝ, Real.exp (-u / 2) * H (u - b)) =
      Real.exp (-b / 2) * ∫ u : ℝ, Real.exp (-u / 2) * H u := by
  have he (u : ℝ) : Real.exp (-u / 2) * H (u - b) =
      Real.exp (-b / 2) * (Real.exp (-(u - b) / 2) * H (u - b)) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self (fun u : ℝ => Real.exp (-u / 2) * H u) b

lemma integrable_weighted_translate {H : ℝ → ℝ}
    (hH : Integrable (fun u : ℝ => Real.exp (-u / 2) * H u)) (b : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-u / 2) * H (u - b)) := by
  convert (hH.comp_sub_right b).const_mul (Real.exp (-b / 2)) using 1
  funext u
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma weighted_translate_le {H : ℝ → ℝ} (hH : ∀ u, 0 ≤ H u) {b : ℝ} (hb : 0 ≤ b) :
    (∫ u : ℝ, Real.exp (-u / 2) * H (u - b)) ≤
      ∫ u : ℝ, Real.exp (-u / 2) * H u := by
  rw [weighted_translate_eq]
  exact mul_le_of_le_one_left (integral_nonneg (fun u => mul_nonneg (Real.exp_pos _).le (hH u)))
    (Real.exp_le_one_iff.mpr (by linarith))

lemma norm_kTestOperator_cube_translated_cutoffMellinSource_le
    (F : SchwartzMap ℝ ℂ) {R c : ℝ} (hR : 1 ≤ R) (hc : 1 ≤ c) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator
      (translatedLogProfile (cutoffMellinSource F R) (Real.log c)))) u‖ ≤
      c ^ 6 * cutoffCubicMajorant F (u - Real.log c) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ hc
  have he : Real.exp u = c * Real.exp (u - Real.log c) := by
    rw [Real.exp_sub, Real.exp_log hc0]
    field_simp
  have hv : (Real.exp u ^ 2) ^ 3 = c ^ 6 * Real.exp (6 * (u - Real.log c)) := by
    rw [← pow_mul, he, mul_pow]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
  rw [kTestOperator_cube_coefficients
    (translatedLogProfile_smooth (cutoffMellinSource_contDiff F R) (Real.log c))]
  calc
    _ ≤ ∑ j : Fin 7, ‖(kCubicCoeff (Real.exp u ^ 2) j : ℂ) *
        iteratedDeriv (j : ℕ) (translatedLogProfile (cutoffMellinSource F R) (Real.log c)) u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 7, (c ^ 6 * (100 * (1 + Real.exp (6 * (u - Real.log c))))) *
        cutoffMellinMajorant F j (u - Real.log c) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_translatedLogProfile]
      have hb := abs_kCubicCoeff_global (sq_nonneg (Real.exp u)) j
      rw [hv] at hb
      have hcoeff : |kCubicCoeff (Real.exp u ^ 2) j| ≤
          c ^ 6 * (100 * (1 + Real.exp (6 * (u - Real.log c)))) := by nlinarith
      exact mul_le_mul hcoeff (norm_iteratedDeriv_cutoffMellinSource_le F hR j _)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; unfold cutoffCubicMajorant; ring

/-- Translation preserves the weighted global budget up to the fixed sixth dilation power. -/
theorem translated_cutoff_weighted_K_budget (F : SchwartzMap ℝ ℂ) {R c : ℝ}
    (hR : 1 ≤ R) (hc : 1 ≤ c) :
    weightedKTestMass (translatedLogProfile (cutoffMellinSource F R) (Real.log c)) +
      weightedKTestMass (kTestOperator (kTestOperator (kTestOperator
        (translatedLogProfile (cutoffMellinSource F R) (Real.log c))))) ≤
      c ^ 6 * cutoffWeightedKBudget F := by
  let f := translatedLogProfile (cutoffMellinSource F R) (Real.log c)
  have hb : 0 ≤ Real.log c := Real.log_nonneg hc
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ hc
  have hi0 : Integrable (fun u : ℝ => Real.exp (-u / 2) * cutoffMellinMajorant F 0 u) := by
    simpa only [Nat.cast_zero, zero_sub, neg_mul, one_div_mul_eq_div, neg_div] using
      integrable_weighted_cutoffMellinMajorant F 0 0
  have hi3 := integrable_weighted_cutoffCubicMajorant F
  have hf := translatedLogProfile_smooth (cutoffMellinSource_contDiff F R) (Real.log c)
  have hfcomp := translatedLogProfile_compact (cutoffMellinSource_hasCompactSupport F
    (zero_lt_one.trans_le hR).ne') (Real.log c)
  have hmass0 : weightedKTestMass f ≤ ∫ u : ℝ, Real.exp (-u / 2) * cutoffMellinMajorant F 0 u := by
    apply (integral_mono (integrable_weightedKTest hf.continuous hfcomp)
      (integrable_weighted_translate hi0 (Real.log c)) (fun u => ?_)).trans
      (weighted_translate_le (cutoffMellinMajorant_nonneg F 0) hb)
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_cutoffMellinSource_le F hR 0 _)
      (Real.exp_pos _).le
  have hmass3 : weightedKTestMass (kTestOperator (kTestOperator (kTestOperator f))) ≤
      c ^ 6 * ∫ u : ℝ, Real.exp (-u / 2) * cutoffCubicMajorant F u := by
    calc
      _ ≤ ∫ u : ℝ, c ^ 6 * (Real.exp (-u / 2) * cutoffCubicMajorant F (u - Real.log c)) := by
        apply integral_mono
          (integrable_weightedKTest
            (kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth hf))).continuous
            (kTestOperator_compact (kTestOperator_compact (kTestOperator_compact hfcomp))))
          ((integrable_weighted_translate hi3 (Real.log c)).const_mul (c ^ 6))
        intro u
        have hh := mul_le_mul_of_nonneg_left
          (norm_kTestOperator_cube_translated_cutoffMellinSource_le F hR hc u) (Real.exp_pos (-u / 2)).le
        convert hh using 1 <;> ring
      _ = c ^ 6 * ∫ u : ℝ, Real.exp (-u / 2) * cutoffCubicMajorant F (u - Real.log c) :=
        integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (weighted_translate_le (cutoffCubicMajorant_nonneg F) hb) (by positivity)
  have hI0 : 0 ≤ ∫ u : ℝ, Real.exp (-u / 2) * cutoffMellinMajorant F 0 u :=
    integral_nonneg (fun u => mul_nonneg (Real.exp_pos _).le (cutoffMellinMajorant_nonneg F 0 u))
  exact (add_le_add (hmass0.trans (le_mul_of_one_le_left hI0 hc6)) hmass3).trans_eq (by
    dsimp only [cutoffWeightedKBudget]
    ring)

lemma oppositeSignTransform_dilate_eq_logProfile (φ : ℝ → ℂ) (s t : ℝ) :
    oppositeSignTransform (dilateDITest φ s) (t : ℂ) =
      (1 / inverseWatsonRoot s : ℝ) • oppositeLogIntegral
        (translatedLogProfile (fun u => φ (Real.exp u)) (Real.log (inverseWatsonRoot s))) t := by
  let c := inverseWatsonRoot s
  have hc : 0 < c := inverseWatsonRoot_pos s
  rw [oppositeSignTransform, ← integral_const_mul]
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ • ((1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp (Real.log x)) *
          translatedLogProfile (fun u => φ (Real.exp u)) (Real.log c) (Real.log x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [dilateDITest, translatedLogProfile, Real.exp_sub, Real.exp_log hx,
        Real.exp_log hc, oppositeSignKernel, Complex.real_smul]
      dsimp only [c]
      push_cast
      field_simp
      <;> ring
    _ = ∫ u : ℝ, (1 / c : ℝ) • (oppositeSignKernel (t : ℂ) (Real.exp u) *
        translatedLogProfile (fun u => φ (Real.exp u)) (Real.log c) u) := by
      exact integral_comp_log_Ioi_zero (fun u : ℝ => (1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp u) *
          translatedLogProfile (fun u => φ (Real.exp u)) (Real.log c) u))
    _ = _ := by rw [integral_smul]; rfl

def sameSignDilationFifthBudget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℝ :=
  2048 * Real.exp Real.pi * cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY)

lemma sameSignDilationFifthBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    0 ≤ sameSignDilationFifthBudget g hY := by
  have hh := cutoff_weighted_K_budget (sameSignVolterraQuotientSchwartz g hY) (R := 1) (le_refl _)
  have h0 := weightedKTestMass_nonneg (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) 1)
  have h3 := weightedKTestMass_nonneg (kTestOperator (kTestOperator (kTestOperator
    (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) 1))))
  unfold sameSignDilationFifthBudget
  have : 0 ≤ cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY) := by linarith
  positivity

/-- Fifth decay for all real frequencies and every genuine physical dilation, uniformly in R. -/
theorem norm_oppositeSignTransform_dilate_cutoffVolterraSource_fifth
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {R : ℝ} (hR : 1 ≤ R) (s t : ℝ) :
    ‖oppositeSignTransform (dilateDITest (cutoffVolterraSource g hY R) s) (t : ℂ)‖ ≤
      sameSignDilationFifthBudget g hY * inverseWatsonRoot s ^ 6 / (1 + |t|) ^ 5 := by
  rw [oppositeSignTransform_dilate_eq_logProfile]
  simp_rw [cutoffVolterraSource_exp_eq_mellin]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (inverseWatsonRoot_pos s))]
  have hc := inverseWatsonRoot_ge_one s
  have hf := translatedLogProfile_smooth
    (cutoffMellinSource_contDiff (sameSignVolterraQuotientSchwartz g hY) R)
    (Real.log (inverseWatsonRoot s))
  have hcomp := translatedLogProfile_compact
    (cutoffMellinSource_hasCompactSupport (sameSignVolterraQuotientSchwartz g hY)
      (zero_lt_one.trans_le hR).ne') (Real.log (inverseWatsonRoot s))
  have hh := (oppositeLogIntegral_weighted_fifth_decay hf hcomp t).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (translated_cutoff_weighted_K_budget (sameSignVolterraQuotientSchwartz g hY) hR hc)
      (by positivity : 0 ≤ 2048 * Real.exp Real.pi)) (by positivity))
  have hinv : 1 / inverseWatsonRoot s ≤ 1 := (div_le_one (inverseWatsonRoot_pos s)).mpr hc
  calc
    _ ≤ ‖oppositeLogIntegral (translatedLogProfile
        (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) R)
        (Real.log (inverseWatsonRoot s))) t‖ := mul_le_of_le_one_left (norm_nonneg _) hinv
    _ ≤ _ := by convert hh using 1 <;> dsimp only [sameSignDilationFifthBudget] <;> ring

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

/-- The true compact inverse sources have one regular fifth-weight dilation budget. -/
theorem diTestProfile_dilate_cutoffVolterraSource_regular_fifth_bound
    (q : C(KSpace, ℝ)) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R : ℝ} (hR : 1 ≤ R) (s : ℝ) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖diTestProfile q (dilateDITest (cutoffVolterraSource g hY R) s) r‖ ≤
      (Real.pi / 2 * sameSignDilationFifthBudget g hY) * inverseWatsonRoot s ^ 6 *
        fifthRegularSurfaceWeight (q r) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ P, cutoffVolterraSource g hY R P ≠ 0 →
      Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  have hroot := inverseWatsonRoot_pos s
  rw [diTestProfile_regular_eq q (dilateDITest_continuous hφ s)
    (mul_pos (Real.exp_pos _) hroot) (dilateDITest_support hcut s) r hr, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) (Real.cosh_pos _)))]
  have hh := mul_le_mul_of_nonneg_left
    (norm_oppositeSignTransform_dilate_cutoffVolterraSource_fifth g hY hR s
      (Real.sqrt (q r - 1 / 4)))
    (show 0 ≤ Real.pi / (2 * Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4))) by positivity)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  convert hh using 1 <;>
    simp only [fifthRegularSurfaceWeight, SpectralProbe.regularSurfaceWeight, div_eq_mul_inv] <;> ring

end

end Erdos287.KuznetsovRadial
