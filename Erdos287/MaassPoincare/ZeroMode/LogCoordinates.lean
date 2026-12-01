module

public import Erdos287.MaassPoincare.ZeroMode.ThresholdBoundary
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

/-- Actual logarithmic-height unitary coordinate for a zero Fourier coefficient. -/
def logProfile (c : ℝ → ℂ) (t : ℝ) : ℂ := (Real.exp (-t / 2) : ℂ) * c (Real.exp t)

def logProfileDerivative (c cp : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-t / 2) : ℂ) * ((Real.exp t : ℂ) * cp (Real.exp t) - (1 / 2 : ℂ) * c (Real.exp t))

lemma halfExp_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.exp (-s / 2) : ℂ))
      ((-1 / 2 : ℂ) * (Real.exp (-t / 2) : ℂ)) t := by
  have hh := (((hasDerivAt_id t).neg.div_const 2).exp).ofReal_comp
  simpa only [id_eq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, mul_comm] using! hh

lemma logProfile_hasDerivAt {c cp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y) (t : ℝ) :
    HasDerivAt (logProfile c) (logProfileDerivative c cp t) t := by
  have hh := (hc (Real.exp t) (Real.exp_pos t)).scomp t (Real.hasDerivAt_exp t)
  have hhc : HasDerivAt (fun s : ℝ => c (Real.exp s)) ((Real.exp t : ℂ) * cp (Real.exp t)) t := by
    simpa only [Function.comp_def, Complex.real_smul] using! hh
  convert! (halfExp_hasDerivAt t).mul hhc using 1
  simp only [logProfileDerivative]
  ring

/-- The genuine zero-mode Euler potential becomes a constant coefficient under logarithmic height. -/
lemma logProfileDerivative_hasDerivAt {c cp : ℝ → ℂ} (d : ℝ)
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp ((((d / y ^ 2 : ℝ) : ℂ)) * c y) y) (t : ℝ) :
    HasDerivAt (logProfileDerivative c cp)
      (((d + 1 / 4 : ℝ) : ℂ) * logProfile c t) t := by
  have hE := (Real.hasDerivAt_exp t).ofReal_comp
  have hC := (hc (Real.exp t) (Real.exp_pos t)).scomp t (Real.hasDerivAt_exp t)
  have hCp := (hcp (Real.exp t) (Real.exp_pos t)).scomp t (Real.hasDerivAt_exp t)
  have hC' : HasDerivAt (fun s : ℝ => c (Real.exp s)) ((Real.exp t : ℂ) * cp (Real.exp t)) t := by
    simpa only [Function.comp_def, Complex.real_smul] using! hC
  have hCp' : HasDerivAt (fun s : ℝ => cp (Real.exp s))
      ((Real.exp t : ℂ) * (((d / (Real.exp t) ^ 2 : ℝ) : ℂ) * c (Real.exp t))) t := by
    simpa only [Function.comp_def, Complex.real_smul] using! hCp
  have hh := (halfExp_hasDerivAt t).mul ((hE.mul hCp').sub (hC'.const_mul (1 / 2 : ℂ)))
  convert! hh using 1
  simp only [logProfile, Pi.mul_apply, Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  have he : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  field_simp
  ring

lemma logProfile_contDiff {c : ℝ → ℂ} (hc : ContDiffOn ℝ 2 c (Ioi (0 : ℝ))) :
    ContDiff ℝ 2 (logProfile c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hC : ContDiffAt ℝ 2 (fun s : ℝ => c (Real.exp s)) t :=
    (hc.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos t))).comp t Real.contDiff_exp.contDiffAt
  have hA : ContDiff ℝ 2 (fun s : ℝ => (Real.exp (-s / 2) : ℂ)) := by
    have hr : ContDiff ℝ 2 (fun s : ℝ => Real.exp (-s / 2)) :=
      Real.contDiff_exp.comp ((contDiff_id.neg).div_const 2)
    exact Complex.ofRealCLM.contDiff.comp hr
  exact hA.contDiffAt.mul hC

lemma norm_logProfile_sq (c : ℝ → ℂ) (t : ℝ) :
    ‖logProfile c t‖ ^ 2 = Real.exp t * ‖c (Real.exp t) / (Real.exp t : ℂ)‖ ^ 2 := by
  have he : 0 < Real.exp t := Real.exp_pos t
  have hA : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have hhalf : Real.exp (-t / 2) ^ 2 = (Real.exp t)⁻¹ := by
    rw [pow_two, ← Real.exp_add]
    have hh : -t / 2 + -t / 2 = -t := by ring
    rw [hh, Real.exp_neg]
  have hnormA : ‖(Real.exp (-t / 2) : ℂ)‖ = Real.exp (-t / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have hnormE : ‖(Real.exp t : ℂ)‖ = Real.exp t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
  have hdiv : ‖c (Real.exp t) / (Real.exp t : ℂ)‖ = ‖c (Real.exp t)‖ / Real.exp t := by
    simpa only [hnormE] using! norm_div (c (Real.exp t)) (Real.exp t : ℂ)
  rw [logProfile, norm_mul, mul_pow, hnormA, hhalf, hdiv]
  field_simp

/-- The real exponential substitution transfers the actual weighted cusp tail to the ordinary
square-integrable half-line profile, with its exact unitary normalization. -/
lemma logProfile_integrable_sq {c : ℝ → ℂ}
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) :
    IntegrableOn (fun t : ℝ => ‖logProfile c t‖ ^ 2) (Ici (0 : ℝ)) := by
  have hh := (integrableOn_comp_exp_Ioi (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) 0).mpr
    (by simpa only [Real.exp_zero] using hL2.mono_set Ioi_subset_Ici_self)
  rw [IntegrableOn, restrict_Ioi_eq_restrict_Ici] at hh
  apply hh.congr
  filter_upwards [] with t
  change Real.exp t * ‖c (Real.exp t) / (Real.exp t : ℂ)‖ ^ 2 = _
  exact (norm_logProfile_sq c t).symm

lemma logProfile_secondDeriv {c cp : ℝ → ℂ} (d : ℝ)
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp ((((d / y ^ 2 : ℝ) : ℂ)) * c y) y) (t : ℝ) :
    deriv (deriv (logProfile c)) t = (((d + 1 / 4 : ℝ) : ℂ) * logProfile c t) := by
  have hd : deriv (logProfile c) = logProfileDerivative c cp :=
    funext (fun s => (logProfile_hasDerivAt hc s).deriv)
  rw [hd]
  exact (logProfileDerivative_hasDerivAt d hc hcp t).deriv

/-- Vanishing of the logarithmic tail extends to every positive height by the genuine complex
second-order initial-value uniqueness theorem. -/
lemma eq_zero_of_logProfile_zero {c cp : ℝ → ℂ} (d : ℝ)
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp ((((d / y ^ 2 : ℝ) : ℂ)) * c y) y)
    (hg : ∀ t : ℝ, 0 < t → logProfile c t = 0) : ∀ y, 0 < y → c y = 0 := by
  have htail : ∀ y : ℝ, 1 < y → c y = 0 := by
    intro y hy
    have hypos : 0 < y := zero_lt_one.trans hy
    have hh := hg (Real.log y) (Real.log_pos hy)
    rw [logProfile, Real.exp_log hypos] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hc2 : c 2 = 0 := htail 2 (by norm_num)
  have hcp2 : cp 2 = 0 := by
    have he : c =ᶠ[𝓝 (2 : ℝ)] (0 : ℝ → ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)] with y hy
      exact htail y hy
    have hd := he.deriv_eq
    rw [(hc 2 (by norm_num)).deriv] at hd
    change cp 2 = deriv (fun _ : ℝ => (0 : ℂ)) 2 at hd
    simpa only [deriv_const] using hd
  have hV : ContinuousOn (fun y : ℝ => (((d / y ^ 2 : ℝ) : ℂ))) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy)))
  have hz := ScalarODE.eq_of_initial_data (g := (0 : ℝ → ℂ)) (g' := (0 : ℝ → ℂ)) hV hc hcp
    (fun y _ => by simpa only [Pi.zero_apply] using! hasDerivAt_const y (0 : ℂ))
    (fun y _ => by simpa only [Pi.zero_apply, mul_zero] using! hasDerivAt_const y (0 : ℂ))
    (by norm_num : (0 : ℝ) < 2) hc2 hcp2
  exact fun y hy => (hz y hy).1

end

end Erdos287.MaassPoincare.ZeroMode
