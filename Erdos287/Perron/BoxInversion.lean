import Erdos287.Perron.BoxMellin
import Erdos287.Perron.Inversion

/-! Inversion of the concrete repeated endpoint-average weights. -/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology

namespace Erdos287.Perron

/-- One endpoint average already makes the Mellin transform vertically integrable. -/
lemma norm_mellin_boxWeight_succ_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (m : ℕ) (t : ℝ) :
    ‖mellin (fun y ↦ (boxWeight h (m + 1) y : ℂ)) ((2 : ℂ) + t * I)‖ ≤
      (2 * (32 / h) ^ (m + 1)) / (1 + t ^ 2) := by
  let z : ℂ := 2 + t * I
  let a : ℝ := 1 + |t|
  let K : ℝ := 32 / h
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [abs_nonneg t]
  have hz : z.re = 2 := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hzpos : 0 < ‖z‖ := (by rw [hz]; norm_num : (0 : ℝ) < z.re).trans_le (re_le_norm z)
  have hK : ‖boxKernel h z‖ ≤ K / a := by
    have hTmp := norm_boxKernel_le (s := z) hh hh1 (by rw [hz]; norm_num) (by rw [hz])
    rw [hzim] at hTmp
    exact hTmp
  have hKsup : ‖boxKernel h z‖ ≤ K := hK.trans (div_le_self (by dsimp [K]; positivity) ha1)
  have hinv : ‖z‖⁻¹ ≤ 2 / a := by
    rw [inv_eq_one_div, div_le_div_iff₀ hzpos ha]
    have hre := re_le_norm z
    have him := abs_im_le_norm z
    rw [hz] at hre
    rw [hzim] at him
    dsimp [a]
    linarith
  rw [mellin_boxWeight hh (m + 1) (by simp)]
  change ‖boxKernel h z ^ (m + 1) / z‖ ≤ _
  calc
    _ = ‖boxKernel h z‖ ^ m * ‖boxKernel h z‖ * ‖z‖⁻¹ := by
      rw [pow_succ, norm_div, norm_mul, norm_pow, div_eq_mul_inv]
    _ ≤ K ^ m * (K / a) * (2 / a) := by gcongr
    _ = (2 * K ^ (m + 1)) / a ^ 2 := by rw [pow_succ]; field_simp
    _ ≤ (2 * K ^ (m + 1)) / (1 + t ^ 2) := by
      apply div_le_div_of_nonneg_left (by dsimp [K]; positivity) (by positivity)
      dsimp [a]
      nlinarith only [abs_nonneg t, sq_abs t]

/-- Absolute convergence needed by Mellin inversion for the actual average weight. -/
theorem verticalIntegrable_mellin_boxWeight {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (m : ℕ) :
    VerticalIntegrable (mellin (fun y ↦ (boxWeight h (m + 1) y : ℂ))) 2 := by
  have heq : (fun t : ℝ ↦ mellin (fun y ↦ (boxWeight h (m + 1) y : ℂ)) (2 + t * I)) =
      (fun t : ℝ ↦ boxKernel h (2 + t * I) ^ (m + 1) / (2 + t * I)) := by
    funext t
    exact mellin_boxWeight hh _ (by simp)
  have hcont : Continuous (fun t : ℝ ↦ mellin (fun y ↦ (boxWeight h (m + 1) y : ℂ)) (2 + t * I)) := by
    rw [heq]
    apply continuous_iff_continuousAt.mpr
    intro t
    have hs0 : (2 + t * I : ℂ) ≠ 0 := ne_zero_of_re_pos (by simp)
    have hk : ContinuousAt (fun v : ℝ ↦ boxKernel h ((2 : ℂ) + v * I)) t :=
      (differentiableAt_boxKernel hh.ne' hs0).continuousAt.comp_of_eq
        (f := fun v : ℝ ↦ (2 : ℂ) + v * I) (x := t) (by fun_prop) rfl
    exact (hk.pow _).div (by fun_prop) hs0
  apply (integrable_inv_one_add_sq.const_mul (2 * (32 / h) ^ (m + 1))).mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  simpa [div_eq_mul_inv] using norm_mellin_boxWeight_succ_le hh hh1 m t

/-- Generic coefficient series and the concrete repeated endpoint-average kernel agree. -/
theorem hasSum_boxWeighted_lSeries {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha : LSeriesSummable a 2)
    {h x : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hx : 0 < x) (m : ℕ) :
    HasSum (fun n : ℕ ↦ a n * (boxWeight h (m + 1) (n / x) : ℂ))
      (verticalIntegral (fun s ↦ (x : ℂ) ^ s * (boxKernel h s ^ (m + 1) / s) * LSeries a s) 2) := by
  have hsum := hasSum_weighted_lSeries ha0 ha hx
    (mellinConvergent_boxWeight hh.le _ (by norm_num))
    (verticalIntegrable_mellin_boxWeight hh hh1 m)
    (fun y hy ↦ ContinuousAt.comp (f := boxWeight h (m + 1)) (x := y)
      Complex.continuous_ofReal.continuousAt (continuousAt_boxWeight_succ hh m hy))
  convert hsum using 1
  rw [verticalIntegral_eq, verticalIntegral_eq]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [mellin_boxWeight hh _ (by simp)]

end Erdos287.Perron
