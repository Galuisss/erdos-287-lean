import Erdos287.KuznetsovRadial.SpectralOrder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

open BesselTransform BesselConnection

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

/-- The explicit uniform real-order majorant of the actual continuous Laplacian parameter. -/
def profileOrderBound (p : C(KSpace, ℝ)) : ℝ := Real.sqrt (1 / 4 + ‖p‖)

lemma profileOrderBound_nonneg (p : C(KSpace, ℝ)) : 0 ≤ profileOrderBound p := Real.sqrt_nonneg _

lemma spectralOrder_re_bound (p : C(KSpace, ℝ)) (r : KSpace) :
    |(spectralOrder (p r)).re| ≤ profileOrderBound p := by
  simp only [spectralOrder, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hr := p.norm_coe_le_norm r
  rw [Real.norm_eq_abs] at hr
  linarith [neg_le_abs (p r)]

/-- The actual real spectral-order cosine/cosh profile, continuous through the spectral threshold. -/
def orderCoshProfile (p : C(KSpace, ℝ)) (v : ℝ) : C(KSpace, ℝ) where
  toFun r := (Complex.cosh (spectralOrder (p r) * (v : ℂ))).re
  continuous_toFun := by
    exact Complex.continuous_re.comp (Complex.continuous_cosh.comp
      ((spectralOrder_continuous.comp p.continuous).mul continuous_const))

omit [CompactSpace KSpace] in
lemma orderCoshProfile_continuous (p : C(KSpace, ℝ)) : Continuous (orderCoshProfile p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ℝ × KSpace =>
    (Complex.cosh (spectralOrder (p q.2) * (q.1 : ℂ))).re)
  exact Complex.continuous_re.comp (Complex.continuous_cosh.comp
    (((spectralOrder_continuous.comp p.continuous).comp continuous_snd).mul
      (Complex.continuous_ofReal.comp continuous_fst)))

lemma norm_orderCoshProfile_le (p : C(KSpace, ℝ)) {v : ℝ} (hv : 0 ≤ v) :
    ‖orderCoshProfile p v‖ ≤ Real.cosh (profileOrderBound p * v) := by
  apply (ContinuousMap.norm_le _ (Real.cosh_pos _).le).mpr
  intro r
  change ‖(Complex.cosh (spectralOrder (p r) * (v : ℂ))).re‖ ≤ _
  calc
    _ ≤ ‖Complex.cosh (spectralOrder (p r) * (v : ℂ))‖ := Complex.abs_re_le_norm _
    _ ≤ Real.cosh ((spectralOrder (p r) * (v : ℂ)).re) := norm_cosh_le_real_cosh _
    _ ≤ _ := by
      apply Real.cosh_le_cosh.mpr
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        abs_mul, abs_of_nonneg hv, abs_of_nonneg (mul_nonneg (profileOrderBound_nonneg p) hv)]
      exact mul_le_mul_of_nonneg_right (spectralOrder_re_bound p r) hv

/-- The genuine K integrand in the Banach space of continuous real spectral profiles. -/
def kProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) : C(KSpace, ℝ) :=
  Real.exp (-x * Real.cosh v) • orderCoshProfile p v

def kFirstProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) : C(KSpace, ℝ) :=
  (-Real.cosh v) • kProfileIntegrand p x v

def kSecondProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) : C(KSpace, ℝ) :=
  Real.cosh v ^ 2 • kProfileIntegrand p x v

omit [CompactSpace KSpace] in
lemma kProfileIntegrand_continuous (p : C(KSpace, ℝ)) (x : ℝ) : Continuous (kProfileIntegrand p x) :=
  ((continuous_const.mul Real.continuous_cosh).rexp).smul (orderCoshProfile_continuous p)

lemma kFirstProfileIntegrand_continuous (p : C(KSpace, ℝ)) (x : ℝ) :
    Continuous (kFirstProfileIntegrand p x) :=
  Real.continuous_cosh.neg.smul (kProfileIntegrand_continuous p x)

lemma kSecondProfileIntegrand_continuous (p : C(KSpace, ℝ)) (x : ℝ) :
    Continuous (kSecondProfileIntegrand p x) :=
  (Real.continuous_cosh.pow 2).smul (kProfileIntegrand_continuous p x)

lemma norm_kProfileIntegrand_le (p : C(KSpace, ℝ)) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖kProfileIntegrand p x v‖ ≤ SpectralKernel.integrand (profileOrderBound p) a v := by
  rw [kProfileIntegrand, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos v]))
    (norm_orderCoshProfile_le p hv) (norm_nonneg _) (Real.exp_pos _).le

lemma norm_kFirstProfileIntegrand_le (p : C(KSpace, ℝ)) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖kFirstProfileIntegrand p x v‖ ≤ SpectralKernel.integrand (profileOrderBound p + 1) a v := by
  rw [kFirstProfileIntegrand, norm_smul, norm_neg, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hh := SpectralKernel.firstIntegrand_majorant (profileOrderBound_nonneg p) (le_refl a) hv
  have hmajor : Real.cosh v * SpectralKernel.integrand (profileOrderBound p) a v ≤
      SpectralKernel.integrand (profileOrderBound p + 1) a v := by
    simpa only [SpectralKernel.firstIntegrand, abs_mul, abs_neg,
      abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _)] using hh
  exact (mul_le_mul_of_nonneg_left (norm_kProfileIntegrand_le p hax hv) (Real.cosh_pos _).le).trans hmajor

lemma norm_kSecondProfileIntegrand_le (p : C(KSpace, ℝ)) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖kSecondProfileIntegrand p x v‖ ≤ SpectralKernel.integrand (profileOrderBound p + 2) a v := by
  rw [kSecondProfileIntegrand, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hh := SpectralKernel.secondIntegrand_majorant (profileOrderBound_nonneg p) (le_refl a) hv
  have hmajor : Real.cosh v ^ 2 * SpectralKernel.integrand (profileOrderBound p) a v ≤
      SpectralKernel.integrand (profileOrderBound p + 2) a v := by
    simpa only [SpectralKernel.secondIntegrand, abs_mul, abs_pow,
      abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _)] using hh
  exact (mul_le_mul_of_nonneg_left (norm_kProfileIntegrand_le p hax hv) (sq_nonneg _)).trans hmajor

lemma integrable_kProfileIntegrand (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kProfileIntegrand p x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (profileOrderBound p) hx).mono'
    (kProfileIntegrand_continuous p x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_kProfileIntegrand_le p le_rfl hv

lemma integrable_kFirstProfileIntegrand (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kFirstProfileIntegrand p x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (profileOrderBound p + 1) hx).mono'
    (kFirstProfileIntegrand_continuous p x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_kFirstProfileIntegrand_le p le_rfl hv

lemma integrable_kSecondProfileIntegrand (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kSecondProfileIntegrand p x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (profileOrderBound p + 2) hx).mono'
    (kSecondProfileIntegrand_continuous p x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_kSecondProfileIntegrand_le p le_rfl hv

/-- The actual native K profile as a Bochner integral in continuous spectral functions. -/
def kProfile (p : C(KSpace, ℝ)) (x : ℝ) : C(KSpace, ℝ) := ∫ v in Ici (0 : ℝ), kProfileIntegrand p x v

def kFirstProfile (p : C(KSpace, ℝ)) (x : ℝ) : C(KSpace, ℝ) := ∫ v in Ici (0 : ℝ), kFirstProfileIntegrand p x v

def kSecondProfile (p : C(KSpace, ℝ)) (x : ℝ) : C(KSpace, ℝ) := ∫ v in Ici (0 : ℝ), kSecondProfileIntegrand p x v

lemma kProfile_apply (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) (r : KSpace) :
    kProfile p x r = (BesselTransform.K (spectralOrder (p r)) x).re := by
  rw [kProfile, ContinuousMap.integral_apply (integrable_kProfileIntegrand p hx), BesselTransform.K]
  change _ = Complex.reCLM (∫ v in Ici (0 : ℝ), kIntegrand (spectralOrder (p r)) x v)
  rw [← Complex.reCLM.integral_comp_comm (integrable_kIntegrand (spectralOrder (p r)) hx)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kProfileIntegrand, orderCoshProfile, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
    smul_eq_mul, BesselTransform.kIntegrand, Complex.reCLM_apply, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma kFirstProfile_apply (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) (r : KSpace) :
    kFirstProfile p x r = (BesselConnection.firstDerivative (spectralOrder (p r)) x).re := by
  rw [kFirstProfile, ContinuousMap.integral_apply (integrable_kFirstProfileIntegrand p hx), firstDerivative]
  change _ = Complex.reCLM (∫ v in Ici (0 : ℝ), firstIntegrand (spectralOrder (p r)) x v)
  rw [← Complex.reCLM.integral_comp_comm (integrable_firstIntegrand (spectralOrder (p r)) hx)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kFirstProfileIntegrand, kProfileIntegrand, orderCoshProfile, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, firstIntegrand, BesselTransform.kIntegrand, Complex.reCLM_apply,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    neg_zero, zero_mul, sub_zero]

lemma kSecondProfile_apply (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) (r : KSpace) :
    kSecondProfile p x r = (BesselConnection.secondDerivative (spectralOrder (p r)) x).re := by
  rw [kSecondProfile, ContinuousMap.integral_apply (integrable_kSecondProfileIntegrand p hx), secondDerivative]
  change _ = Complex.reCLM (∫ v in Ici (0 : ℝ), secondIntegrand (spectralOrder (p r)) x v)
  rw [← Complex.reCLM.integral_comp_comm (integrable_secondIntegrand (spectralOrder (p r)) hx)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kSecondProfileIntegrand, kProfileIntegrand, orderCoshProfile, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, secondIntegrand, BesselTransform.kIntegrand, Complex.reCLM_apply,
    pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero]

lemma hasDerivAt_kProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) :
    HasDerivAt (fun x => kProfileIntegrand p x v) (kFirstProfileIntegrand p x v) x := by
  have hh := ((((hasDerivAt_id x).mul_const (Real.cosh v)).neg.exp).smul_const (orderCoshProfile p v))
  convert hh using 1
  · funext z
    simp only [kProfileIntegrand, Pi.neg_apply, id_eq, neg_mul]
  · simp only [kProfileIntegrand, kFirstProfileIntegrand, id_eq, Pi.neg_apply, one_mul, smul_smul]
    congr 1
    ring

lemma hasDerivAt_kFirstProfileIntegrand (p : C(KSpace, ℝ)) (x v : ℝ) :
    HasDerivAt (fun x => kFirstProfileIntegrand p x v) (kSecondProfileIntegrand p x v) x := by
  have hh := (hasDerivAt_kProfileIntegrand p x v).const_smul (-Real.cosh v)
  convert hh using 1
  · rfl
  · simp only [kFirstProfileIntegrand, kSecondProfileIntegrand, smul_smul, neg_mul_neg, pow_two]

/-- Actual strong differentiation of the native K profile in the continuous spectral-function
Banach space, justified by one uniform integrable majorant. -/
theorem hasDerivAt_kProfile (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kProfile p) (kFirstProfile p x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ)))
    (F := fun x v => kProfileIntegrand p x v) (F' := fun x v => kFirstProfileIntegrand p x v)
    (bound := SpectralKernel.integrand (profileOrderBound p + 1) (x / 2)) hn
    (Eventually.of_forall (fun s => (kProfileIntegrand_continuous p s).aestronglyMeasurable))
    (integrable_kProfileIntegrand p hx) (kFirstProfileIntegrand_continuous p x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      exact norm_kFirstProfileIntegrand_le p hs.1 hv)
    (SpectralKernel.integrable_integrand (profileOrderBound p + 1) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_kProfileIntegrand p s v))
  exact hh.2

/-- Actual strong second differentiation of the native K profile. -/
theorem hasDerivAt_kFirstProfile (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kFirstProfile p) (kSecondProfile p x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ)))
    (F := fun x v => kFirstProfileIntegrand p x v) (F' := fun x v => kSecondProfileIntegrand p x v)
    (bound := SpectralKernel.integrand (profileOrderBound p + 2) (x / 2)) hn
    (Eventually.of_forall (fun s => (kFirstProfileIntegrand_continuous p s).aestronglyMeasurable))
    (integrable_kFirstProfileIntegrand p hx) (kSecondProfileIntegrand_continuous p x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      exact norm_kSecondProfileIntegrand_le p hs.1 hv)
    (SpectralKernel.integrable_integrand (profileOrderBound p + 2) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_kFirstProfileIntegrand p s v))
  exact hh.2

lemma norm_kProfile_le (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    ‖kProfile p x‖ ≤ SpectralKernel.K (profileOrderBound p) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖kProfileIntegrand p x v‖ := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae (integrable_kProfileIntegrand p hx).norm
      (SpectralKernel.integrable_integrand (profileOrderBound p) hx)
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
          exact norm_kProfileIntegrand_le p le_rfl hv)

lemma norm_kFirstProfile_le (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    ‖kFirstProfile p x‖ ≤ SpectralKernel.K (profileOrderBound p + 1) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖kFirstProfileIntegrand p x v‖ := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae (integrable_kFirstProfileIntegrand p hx).norm
      (SpectralKernel.integrable_integrand (profileOrderBound p + 1) hx)
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
          exact norm_kFirstProfileIntegrand_le p le_rfl hv)

/-- The exact native Bessel equation for continuous spectral profiles. -/
theorem kProfile_equation (p : C(KSpace, ℝ)) {x : ℝ} (hx : 0 < x) :
    (x ^ 2 : ℝ) • kSecondProfile p x + x • kFirstProfile p x -
      (ContinuousMap.const KSpace (x ^ 2 + 1 / 4) - p) * kProfile p x = 0 := by
  ext r
  simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply, smul_eq_mul,
    kProfile_apply p hx, kFirstProfile_apply p hx, kSecondProfile_apply p hx]
  have hh := K_bessel_equation (spectralOrder (p r)) hx
  rw [spectralOrder_sq] at hh
  have hcoeff : (x : ℂ) ^ 2 + ((1 / 4 - p r : ℝ) : ℂ) = ((x ^ 2 + 1 / 4 - p r : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcoeff, ← Complex.ofReal_pow] at hh
  have hre := congrArg Complex.re hh
  simpa only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] using hre

end Erdos287.KuznetsovRadial
