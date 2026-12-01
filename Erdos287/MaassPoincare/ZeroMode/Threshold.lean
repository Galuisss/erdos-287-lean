module

public import Erdos287.MaassPoincare.ZeroMode.Classification
public import Erdos287.MaassPoincare.ZeroMode.Tail

@[expose] public section

namespace Erdos287.MaassPoincare.ZeroMode

open Set MeasureTheory

noncomputable section

lemma powerDerivative_eq_div (a : ℝ) {y : ℝ} (hy : 0 < y) :
    powerDerivative a y = (((a / y : ℝ) : ℂ)) * power a y := by
  rw [powerDerivative, Real.rpow_sub_one hy.ne']
  simp only [power, Complex.ofReal_mul, Complex.ofReal_div]
  ring

/-- The second genuine zero-mode solution at the spectral threshold `λ=1/4`. -/
def logPower (y : ℝ) : ℂ := power (1 / 2) y * (Real.log y : ℂ)

def logPowerDerivative (y : ℝ) : ℂ :=
  powerDerivative (1 / 2) y * (Real.log y : ℂ) + power (1 / 2) y / (y : ℂ)

lemma realLog_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((1 : ℂ) / (y : ℂ)) y := by
  simpa only [one_div, Complex.ofReal_inv] using! (Real.hasDerivAt_log hy.ne').ofReal_comp

lemma logPower_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt logPower (logPowerDerivative y) y := by
  convert! (power_hasDerivAt (1 / 2) hy).mul (realLog_hasDerivAt hy) using 1
  simp only [logPowerDerivative]
  ring

lemma logPowerDerivative_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt logPowerDerivative ((((-1 / 4 / y ^ 2 : ℝ) : ℂ)) * logPower y) y := by
  have hden : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x := y))
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have h1 := (powerDerivative_hasDerivAt_potential (1 / 2) hy).mul (realLog_hasDerivAt hy)
  have h2 := (power_hasDerivAt (1 / 2) hy).div hden hyC
  convert! h1.add h2 using 1
  rw [powerDerivative_eq_div (1 / 2) hy]
  simp only [logPower, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_pow]
  field_simp
  ring

@[simp] lemma logPower_one : logPower 1 = 0 := by simp [logPower]

@[simp] lemma logPowerDerivative_one : logPowerDerivative 1 = 1 := by simp [logPowerDerivative]

/-- Exact initial-data solution for the repeated-root Euler equation. -/
def thresholdInitial (u v : ℂ) (y : ℝ) : ℂ :=
  u * power (1 / 2) y + (v - u / 2) * logPower y

def thresholdInitialDerivative (u v : ℂ) (y : ℝ) : ℂ :=
  u * powerDerivative (1 / 2) y + (v - u / 2) * logPowerDerivative y

lemma thresholdInitial_hasDerivAt (u v : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (thresholdInitial u v) (thresholdInitialDerivative u v y) y :=
  ((power_hasDerivAt (1 / 2) hy).const_mul _).add ((logPower_hasDerivAt hy).const_mul _)

lemma thresholdInitialDerivative_hasDerivAt (u v : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (thresholdInitialDerivative u v)
      ((((-1 / 4 / y ^ 2 : ℝ) : ℂ)) * thresholdInitial u v y) y := by
  have hh : HasDerivAt (powerDerivative (1 / 2))
      ((((-1 / 4 / y ^ 2 : ℝ) : ℂ)) * power (1 / 2) y) y := by
    have he : (1 / 2 : ℝ) * (1 / 2 - 1) = -1 / 4 := by ring
    simpa only [he] using powerDerivative_hasDerivAt_potential (1 / 2) hy
  convert! (hh.const_mul u).add ((logPowerDerivative_hasDerivAt hy).const_mul (v - u / 2)) using 1
  simp only [thresholdInitial]
  ring

@[simp] lemma thresholdInitial_one (u v : ℂ) : thresholdInitial u v 1 = u := by simp [thresholdInitial]

@[simp] lemma thresholdInitialDerivative_one (u v : ℂ) : thresholdInitialDerivative u v 1 = v := by
  simp only [thresholdInitialDerivative, powerDerivative_one, logPowerDerivative_one, mul_one]
  norm_num
  ring

/-- Complete actual zero-mode solution space at eigenvalue one quarter. -/
lemma exists_threshold_combination {c cp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp ((((-1 / 4 / y ^ 2 : ℝ) : ℂ)) * c y) y) :
    ∃ A B : ℂ, ∀ y, 0 < y → c y = power (1 / 2) y * (A + B * (Real.log y : ℂ)) := by
  have hV : ContinuousOn (fun y : ℝ => (((-1 / 4 / y ^ 2 : ℝ) : ℂ))) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy)))
  have he := ScalarODE.eq_of_initial_data hV hc hcp
    (fun y hy => thresholdInitial_hasDerivAt (c 1) (cp 1) hy)
    (fun y hy => thresholdInitialDerivative_hasDerivAt (c 1) (cp 1) hy)
    (by norm_num : (0 : ℝ) < 1) (thresholdInitial_one _ _).symm (thresholdInitialDerivative_one _ _).symm
  refine ⟨c 1, cp 1 - c 1 / 2, fun y hy => ?_⟩
  rw [(he y hy).1]
  simp only [thresholdInitial, logPower]
  ring

end

end Erdos287.MaassPoincare.ZeroMode
