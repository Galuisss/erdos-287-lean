import Erdos287.MangoldtPerron.PoleTransform

/-! Exact inverse integral for the averaged principal pole. -/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology

namespace Erdos287.MangoldtPerron

private lemma inv_norm_le_two_div {s : ℂ} (hre : (1 : ℝ) ≤ s.re) :
    ‖s‖⁻¹ ≤ 2 / (1 + |s.im|) := by
  have hspos : 0 < ‖s‖ := (zero_lt_one.trans_le hre).trans_le (re_le_norm s)
  rw [inv_eq_one_div, div_le_div_iff₀ hspos (by positivity)]
  linarith [re_le_norm s, abs_im_le_norm s]

lemma norm_mellin_poleWeight_le {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 400) (m : ℕ) (t : ℝ) :
    ‖mellin (fun y ↦ (poleWeight h m y : ℂ)) ((2 : ℂ) + t * I)‖ ≤
      (4 * (2 : ℝ) ^ m) / (1 + t ^ 2) := by
  let s : ℂ := 2 + t * I
  let a : ℝ := 1 + |t|
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : s.re = 2 := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hs1 : (s - 1).re = 1 := by norm_num [hs]
  have hs1im : (s - 1).im = t := by simp [hsim]
  have hinv : ‖s‖⁻¹ ≤ 2 / a := by
    have h := inv_norm_le_two_div (s := s) (by rw [hs]; norm_num)
    rw [hsim] at h
    exact h
  have hinv1 : ‖s - 1‖⁻¹ ≤ 2 / a := by
    have h := inv_norm_le_two_div (s := s - 1) (by rw [hs1])
    rw [hs1im] at h
    exact h
  have hk : ‖Perron.boxKernel h s‖ ^ m ≤ (2 : ℝ) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (MangoldtKernel.norm_boxKernel_le_two hh hsmall
      (by rw [hs]; norm_num) (by rw [hs])) _
  rw [mellin_poleWeight hh m (by simp)]
  change ‖Perron.boxKernel h s ^ m / (s * (s - 1))‖ ≤ _
  calc _ = ‖Perron.boxKernel h s‖ ^ m * ‖s‖⁻¹ * ‖s - 1‖⁻¹ := by
           rw [norm_div, norm_pow, norm_mul, div_eq_mul_inv, mul_inv_rev]
           ring
       _ ≤ (2 : ℝ) ^ m * (2 / a) * (2 / a) := by gcongr
       _ = (4 * (2 : ℝ) ^ m) / a ^ 2 := by field_simp; ring
       _ ≤ (4 * (2 : ℝ) ^ m) / (1 + t ^ 2) := by
           apply div_le_div_of_nonneg_left (by positivity) (by positivity)
           dsimp [a]
           nlinarith only [abs_nonneg t, sq_abs t]

lemma verticalIntegrable_mellin_poleWeight {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 400) (m : ℕ) :
    VerticalIntegrable (mellin (fun y ↦ (poleWeight h m y : ℂ))) 2 := by
  have heq : (fun t : ℝ ↦ mellin (fun y ↦ (poleWeight h m y : ℂ)) (2 + t * I)) =
      (fun t : ℝ ↦ Perron.boxKernel h (2 + t * I) ^ m / ((2 + t * I) * (2 + t * I - 1))) := by
    funext t
    exact mellin_poleWeight hh _ (by simp)
  have hcont : Continuous (fun t : ℝ ↦ mellin (fun y ↦ (poleWeight h m y : ℂ)) (2 + t * I)) := by
    rw [heq]
    apply continuous_iff_continuousAt.mpr
    intro t
    have hs0 : (2 + t * I : ℂ) ≠ 0 := ne_zero_of_re_pos (by simp)
    have hs1 : (2 + t * I - 1 : ℂ) ≠ 0 := ne_zero_of_re_pos (by simp)
    have hk : ContinuousAt (fun v : ℝ ↦ Perron.boxKernel h ((2 : ℂ) + v * I)) t :=
      (Perron.differentiableAt_boxKernel hh.ne' hs0).continuousAt.comp_of_eq
        (f := fun v : ℝ ↦ (2 : ℂ) + v * I) (x := t) (by fun_prop) rfl
    exact (hk.pow _).div (by fun_prop) (mul_ne_zero hs0 hs1)
  apply (integrable_inv_one_add_sq.const_mul (4 * (2 : ℝ) ^ m)).mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  simpa [div_eq_mul_inv] using norm_mellin_poleWeight_le hh hsmall m t

/-- The principal-pole integral, computed through the actual averaged cutoff. -/
theorem pole_contour_formula {h x : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 400) (hx : 1 ≤ x) (m : ℕ) :
    Perron.verticalIntegral (fun s ↦ (x : ℂ) ^ s * Perron.boxKernel h s ^ m / (s * (s - 1))) 2 =
      (x : ℂ) * Perron.boxKernel h 1 ^ m - 1 := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hy : 0 < 1 / x := one_div_pos.mpr hxpos
  have hy1 : 1 / x ≤ 1 := (div_le_one hxpos).mpr hx
  have hInv := mellinInv_mellin_eq 2 (fun y ↦ (poleWeight h m y : ℂ)) hy
    (mellinConvergent_poleWeight hh.le m (by norm_num))
    (verticalIntegrable_mellin_poleWeight hh hsmall m)
    (ContinuousAt.comp (f := poleWeight h m) (x := 1 / x)
      Complex.continuous_ofReal.continuousAt (continuousAt_poleWeight hh.le m hy))
  have heq : mellinInv 2 (mellin (fun y ↦ (poleWeight h m y : ℂ))) (1 / x) =
      Perron.verticalIntegral (fun s ↦ (x : ℂ) ^ s * Perron.boxKernel h s ^ m / (s * (s - 1))) 2 := by
    rw [mellinInv, Perron.verticalIntegral_eq]
    simp only [Complex.real_smul, smul_eq_mul, ofReal_div, ofReal_mul, ofReal_one, ofReal_ofNat]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [mellin_poleWeight hh m (by simp), one_div, inv_cpow_ofReal_nonneg hxpos.le]
    simp only [one_cpow, cpow_neg, one_div, inv_inv]
    ring
  rw [heq] at hInv
  calc _ = (poleWeight h m (1 / x) : ℂ) := hInv
       _ = ((boxFactor h ^ m / (1 / x) - 1 : ℝ) : ℂ) :=
         congrArg (fun v : ℝ ↦ (v : ℂ)) (poleWeight_eq_of_le_one hh.le m hy hy1)
       _ = _ := by
         push_cast
         rw [ofReal_boxFactor hh]
         field_simp

end Erdos287.MangoldtPerron
