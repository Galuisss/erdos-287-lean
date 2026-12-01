import Erdos287.KuznetsovRadial.SameSignAbelGreen

/-! The actual Abel Green integral becomes the explicit log-tanh convolution kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def logTanhKernel (u : ℝ) : ℝ := Real.log |Real.tanh (u / 2)|

lemma logTanhKernel_neg (u : ℝ) : logTanhKernel (-u) = logTanhKernel u := by
  simp only [logTanhKernel, neg_div, Real.tanh_neg, abs_neg]

def symmetricAbelGreen (s t : ℝ) : ℝ :=
  ∫ r : ℝ in Ioc 1 (min s t), abelGreenIntegrand s t r

lemma symmetricAbelGreen_comm (s t : ℝ) : symmetricAbelGreen s t = symmetricAbelGreen t s := by
  unfold symmetricAbelGreen
  rw [min_comm]
  apply integral_congr_ae
  exact Eventually.of_forall (fun r => by dsimp only [abelGreenIntegrand]; rw [mul_comm])

lemma abelGreen_hyperbolic_ordered {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    abelGreenIntegral (Real.cosh u) (Real.cosh v) =
      (1 / 2 : ℝ) * (logTanhKernel (u + v) - logTanhKernel (u - v)) := by
  have hu : 0 < u := hv.trans hvu
  let a : ℝ := (u + v) / 2
  let b : ℝ := (u - v) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hSa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hSb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hTa : 0 < Real.tanh a := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hSa (Real.cosh_pos a)
  have hTb : 0 < Real.tanh b := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hSb (Real.cosh_pos b)
  have hsum : Real.sinh u + Real.sinh v = 2 * Real.sinh a * Real.cosh b := by
    rw [show u = a + b by dsimp [a, b]; ring, show v = a - b by dsimp [a, b]; ring,
      Real.sinh_add, Real.sinh_sub]
    ring
  have hdiff : Real.sinh u - Real.sinh v = 2 * Real.cosh a * Real.sinh b := by
    rw [show u = a + b by dsimp [a, b]; ring, show v = a - b by dsimp [a, b]; ring,
      Real.sinh_add, Real.sinh_sub]
    ring
  have hd : Real.cosh u ^ 2 - Real.cosh v ^ 2 =
      4 * Real.sinh a * Real.cosh a * Real.sinh b * Real.cosh b := by
    calc
      _ = Real.sinh u ^ 2 - Real.sinh v ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_sq_sub_sinh_sq v]
      _ = (Real.sinh u + Real.sinh v) * (Real.sinh u - Real.sinh v) := by ring
      _ = _ := by rw [hsum, hdiff]; ring
  have hdp : 0 < Real.cosh u ^ 2 - Real.cosh v ^ 2 := by rw [hd]; positivity
  have hRatio : ((Real.sinh u + Real.sinh v) / Real.sqrt (Real.cosh u ^ 2 - Real.cosh v ^ 2)) ^ 2 =
      Real.tanh a / Real.tanh b := by
    rw [div_pow, Real.sq_sqrt hdp.le, hsum, hd, Real.tanh_eq_sinh_div_cosh,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [hSa.ne', hSb.ne', (Real.cosh_pos a).ne', (Real.cosh_pos b).ne']
    <;> ring
  have hlog : Real.log ((Real.sinh u + Real.sinh v) /
      Real.sqrt (Real.cosh u ^ 2 - Real.cosh v ^ 2)) =
        (1 / 2 : ℝ) * (Real.log (Real.tanh a) - Real.log (Real.tanh b)) := by
    calc
      _ = (1 / 2 : ℝ) * Real.log (((Real.sinh u + Real.sinh v) /
          Real.sqrt (Real.cosh u ^ 2 - Real.cosh v ^ 2)) ^ 2) := by rw [Real.log_pow]; ring
      _ = _ := by rw [hRatio, Real.log_div hTa.ne' hTb.ne']
  have hvc : 1 < Real.cosh v := Real.one_lt_cosh.mpr hv.ne'
  have huc : Real.cosh v < Real.cosh u := Real.cosh_lt_cosh.mpr (by
    simpa only [abs_of_pos hu, abs_of_pos hv] using hvu)
  rw [abelGreenIntegral_eq_log hvc huc]
  have hsU : Real.sqrt (Real.cosh u ^ 2 - 1) = Real.sinh u := by
    rw [show Real.cosh u ^ 2 - 1 = Real.sinh u ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq u],
      Real.sqrt_sq (Real.sinh_pos_iff.mpr hu).le]
  have hsV : Real.sqrt (Real.cosh v ^ 2 - 1) = Real.sinh v := by
    rw [show Real.cosh v ^ 2 - 1 = Real.sinh v ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq v],
      Real.sqrt_sq (Real.sinh_pos_iff.mpr hv).le]
  rw [hsU, hsV, hlog]
  simp only [logTanhKernel]
  change (1 / 2 : ℝ) * (Real.log (Real.tanh a) - Real.log (Real.tanh b)) =
    (1 / 2 : ℝ) * (Real.log |Real.tanh a| - Real.log |Real.tanh b|)
  rw [abs_of_pos hTa, abs_of_pos hTb]

/-- The exact real log-tanh kernel of the genuine positive Abel-energy integral. -/
theorem symmetricAbelGreen_hyperbolic {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    symmetricAbelGreen (Real.cosh u) (Real.cosh v) =
      (1 / 2 : ℝ) * (logTanhKernel (u + v) - logTanhKernel (u - v)) := by
  have hordered {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
      symmetricAbelGreen (Real.cosh u) (Real.cosh v) =
        (1 / 2 : ℝ) * (logTanhKernel (u + v) - logTanhKernel (u - v)) := by
    have hu := hv.trans hvu
    have hc : Real.cosh v ≤ Real.cosh u := (Real.cosh_lt_cosh.mpr (by
      simpa only [abs_of_pos hu, abs_of_pos hv] using hvu)).le
    rw [symmetricAbelGreen, min_eq_right hc]
    exact abelGreen_hyperbolic_ordered hv hvu
  rcases lt_or_gt_of_ne huv with huv | hvu
  · rw [symmetricAbelGreen_comm, hordered hu huv]
    rw [add_comm v u, show v - u = -(u - v) by ring, logTanhKernel_neg]
  · exact hordered hv hvu

end

end Erdos287.KuznetsovRadial
