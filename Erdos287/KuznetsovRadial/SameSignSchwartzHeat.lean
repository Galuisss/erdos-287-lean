import Erdos287.KuznetsovRadial.SameSignScaledAbel

/-! Genuine hyperbolic pullbacks of arbitrary Schwartz sources and their differential jets. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def schwartzCoshVector (F : SchwartzMap ℝ ℂ) (u : ℝ) : ℂ := F (Real.cosh u)
def schwartzHeatVector (F : SchwartzMap ℝ ℂ) (u : ℝ) : ℂ := Real.sinh u • F (Real.cosh u)

lemma continuous_schwartzCoshVector (F : SchwartzMap ℝ ℂ) : Continuous (schwartzCoshVector F) :=
  F.continuous.comp Real.continuous_cosh

lemma continuous_schwartzHeatVector (F : SchwartzMap ℝ ℂ) : Continuous (schwartzHeatVector F) :=
  Real.continuous_sinh.smul (continuous_schwartzCoshVector F)

lemma schwartzHeatVector_neg (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    schwartzHeatVector F (-u) = -schwartzHeatVector F u := by
  simp only [schwartzHeatVector, Real.sinh_neg, Real.cosh_neg, neg_smul]

lemma exp_abs_le_two_cosh (u : ℝ) : Real.exp |u| ≤ 2 * Real.cosh u := by
  rw [← Real.cosh_abs u, Real.cosh_eq]
  linarith [Real.exp_pos (-|u|)]

lemma norm_schwartzCoshVector_le (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    ‖schwartzCoshVector F u‖ ≤ (2 * (SchwartzMap.seminorm ℂ 1 0) F) * Real.exp (-|u|) := by
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 1 (Real.cosh u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u), pow_one] at hs
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ ‖F (Real.cosh u)‖ * (2 * Real.cosh u) := mul_le_mul_of_nonneg_left (exp_abs_le_two_cosh u) (norm_nonneg _)
    _ ≤ _ := by nlinarith

lemma norm_schwartzHeatVector_le (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    ‖schwartzHeatVector F u‖ ≤ (2 * (SchwartzMap.seminorm ℂ 2 0) F) * Real.exp (-|u|) := by
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 (Real.cosh u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)] at hs
  have hsc : |Real.sinh u| ≤ Real.cosh u := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u, abs_nonneg (Real.sinh u), sq_abs (Real.sinh u)]
  have hm : ‖schwartzHeatVector F u‖ * Real.cosh u ≤ (SchwartzMap.seminorm ℂ 2 0) F := by
    rw [schwartzHeatVector, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ Real.cosh u * ‖F (Real.cosh u)‖ * Real.cosh u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (norm_nonneg _)) (Real.cosh_pos u).le
      _ = (Real.cosh u) ^ 2 * ‖F (Real.cosh u)‖ := by ring
      _ ≤ _ := hs
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ ‖schwartzHeatVector F u‖ * (2 * Real.cosh u) :=
      mul_le_mul_of_nonneg_left (exp_abs_le_two_cosh u) (norm_nonneg _)
    _ ≤ _ := by nlinarith

lemma integrable_of_abs_exp_bound {f : ℝ → ℂ} (hc : Continuous f) {C : ℝ}
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C * Real.exp (-|u|)) : Integrable f := by
  have hm : IntegrableOn f (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul C).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    simpa only [one_mul, abs_of_nonpos (show u ≤ 0 from hu), neg_neg] using hb u
  have hp : IntegrableOn f (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul C).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [neg_one_mul, abs_of_pos (show 0 < u from hu)] using hb u
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

theorem integrable_schwartzCoshVector (F : SchwartzMap ℝ ℂ) : Integrable (schwartzCoshVector F) :=
  integrable_of_abs_exp_bound (continuous_schwartzCoshVector F) (norm_schwartzCoshVector_le F)

theorem integrable_schwartzHeatVector (F : SchwartzMap ℝ ℂ) : Integrable (schwartzHeatVector F) :=
  integrable_of_abs_exp_bound (continuous_schwartzHeatVector F) (norm_schwartzHeatVector_le F)

def schwartzHeatJet (F : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun q : ℝ => (q : ℂ)) F +
    SchwartzMap.smulLeftCLM ℂ (fun q : ℝ => ((q ^ 2 - 1 : ℝ) : ℂ)) (SchwartzMap.derivCLM ℂ ℂ F)

lemma schwartzHeatJet_apply (F : SchwartzMap ℝ ℂ) (q : ℝ) :
    schwartzHeatJet F q = (q : ℂ) * F q + ((q ^ 2 - 1 : ℝ) : ℂ) * deriv F q := by
  simp only [schwartzHeatJet, add_apply, SchwartzMap.smulLeftCLM_apply (by fun_prop :
    (fun q : ℝ => (q : ℂ)).HasTemperateGrowth), SchwartzMap.smulLeftCLM_apply (by fun_prop :
    (fun q : ℝ => ((q ^ 2 - 1 : ℝ) : ℂ)).HasTemperateGrowth), SchwartzMap.derivCLM_apply, smul_eq_mul]

theorem hasDerivAt_schwartzCoshVector (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    HasDerivAt (schwartzCoshVector F) (schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ F) u) u := by
  exact (((F.smooth ⊤).differentiable (by simp) (Real.cosh u)).hasDerivAt).scomp u (Real.hasDerivAt_cosh u)

theorem hasDerivAt_schwartzHeatVector (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    HasDerivAt (schwartzHeatVector F) (schwartzCoshVector (schwartzHeatJet F) u) u := by
  have hd := (Real.hasDerivAt_sinh u).smul
    ((((F.smooth ⊤).differentiable (by simp) (Real.cosh u)).hasDerivAt).scomp u (Real.hasDerivAt_cosh u))
  convert! hd using 1
  rw [schwartzCoshVector, schwartzHeatJet_apply]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, Function.comp_apply]
  have hh : ((Real.cosh u : ℂ) ^ 2 - 1) = (Real.sinh u : ℂ) ^ 2 := by
    exact_mod_cast (show Real.cosh u ^ 2 - 1 = Real.sinh u ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq u])
  rw [hh]
  ring

lemma deriv_schwartzCoshVector (F : SchwartzMap ℝ ℂ) :
    deriv (schwartzCoshVector F) = schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ F) :=
  funext (fun u => (hasDerivAt_schwartzCoshVector F u).deriv)

lemma deriv_schwartzHeatVector (F : SchwartzMap ℝ ℂ) :
    deriv (schwartzHeatVector F) = schwartzCoshVector (schwartzHeatJet F) :=
  funext (fun u => (hasDerivAt_schwartzHeatVector F u).deriv)

end

end Erdos287.KuznetsovRadial
