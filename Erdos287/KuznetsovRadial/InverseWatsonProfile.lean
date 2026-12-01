import Erdos287.KuznetsovRadial.InverseWatsonUniform
import Erdos287.KuznetsovRadial.KProfile

/-! Inverse Watson as an actual Bochner identity of continuous native spectral profiles. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def doubleOrderCoordinate (q : C(KSpace, ℝ)) : C(KSpace, ℝ) :=
  (4 : ℝ) • q - ContinuousMap.const KSpace (3 / 4)

lemma doubleOrderCoordinate_apply (q : C(KSpace, ℝ)) (r : KSpace) :
    doubleOrderCoordinate q r = 4 * q r - 3 / 4 := rfl

lemma spectralOrder_double (r : ℝ) : spectralOrder (4 * r - 3 / 4) = 2 * spectralOrder r := by
  unfold spectralOrder
  rw [show 1 / 4 - (4 * r - 3 / 4) = 4 * (1 / 4 - r) by ring,
    show 4 * r - 3 / 4 - 1 / 4 = 4 * (r - 1 / 4) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num
  push_cast
  ring

def inverseWatsonProductProfile (q : C(KSpace, ℝ)) (P d : ℝ) : C(KSpace, ℝ) :=
  kProfile q (watsonLeftArgument P d) * kProfile q (watsonRightArgument P d)

theorem continuous_inverseWatsonProductProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) :
    Continuous (inverseWatsonProductProfile q P) := by
  have hL : Continuous (fun d : ℝ => kProfile q (watsonLeftArgument P d)) := by
    apply continuous_iff_continuousAt.mpr
    intro d
    exact ContinuousAt.comp (f := watsonLeftArgument P) (x := d)
      (hasDerivAt_kProfile q (watson_product_arguments hP d).1).continuousAt
      (by unfold watsonLeftArgument; fun_prop)
  have hR : Continuous (fun d : ℝ => kProfile q (watsonRightArgument P d)) := by
    apply continuous_iff_continuousAt.mpr
    intro d
    exact ContinuousAt.comp (f := watsonRightArgument P) (x := d)
      (hasDerivAt_kProfile q (watson_product_arguments hP d).2.1).continuousAt
      (by unfold watsonRightArgument; fun_prop)
  exact hL.mul hR

lemma inverseWatsonProductProfile_apply (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P)
    (d : ℝ) (r : KSpace) :
    inverseWatsonProductProfile q P d r =
      (BesselTransform.K (spectralOrder (q r)) (watsonLeftArgument P d) *
        BesselTransform.K (spectralOrder (q r)) (watsonRightArgument P d)).re := by
  obtain ⟨hL, hR, _, _⟩ := watson_product_arguments hP d
  rw [inverseWatsonProductProfile, ContinuousMap.mul_apply, kProfile_apply q hL r,
    kProfile_apply q hR r]
  have hc : (((BesselTransform.K (spectralOrder (q r)) (watsonLeftArgument P d)).re *
      (BesselTransform.K (spectralOrder (q r)) (watsonRightArgument P d)).re : ℝ) : ℂ) =
      BesselTransform.K (spectralOrder (q r)) (watsonLeftArgument P d) *
        BesselTransform.K (spectralOrder (q r)) (watsonRightArgument P d) := by
    rw [Complex.ofReal_mul, K_spectralOrder_real, K_spectralOrder_real]
  simpa only [Complex.ofReal_re] using congrArg Complex.re hc

theorem norm_inverseWatsonProductProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) (d : ℝ) :
    ‖inverseWatsonProductProfile q P d‖ ≤
      inverseWatsonProductCoefficient (profileOrderBound q) P * (1 + d ^ 2)⁻¹ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (inverseWatsonProductCoefficient_nonnegative hP)
    (by positivity))).mpr
  intro r
  rw [inverseWatsonProductProfile_apply q hP d r]
  exact (Complex.abs_re_le_norm _).trans
    (inverseWatson_product_uniform_bound (spectralOrder (q r)) hP (spectralOrder_re_bound q r) d)

theorem integrable_inverseWatsonProductProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) :
    Integrable (inverseWatsonProductProfile q P) := by
  apply (integrable_inv_one_add_sq.const_mul (inverseWatsonProductCoefficient (profileOrderBound q) P)).mono'
    (continuous_inverseWatsonProductProfile q hP).aestronglyMeasurable
  exact Eventually.of_forall (norm_inverseWatsonProductProfile q hP)

/-- The order-doubled native K profile is the genuine Bochner integral of native K products,
uniformly through the regular/exceptional spectral threshold. -/
theorem inverse_watson_profile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) :
    (1 / (2 * Real.pi) : ℝ) • (∫ d : ℝ, inverseWatsonProductProfile q P d) =
      kProfile (doubleOrderCoordinate q) P := by
  ext r
  rw [ContinuousMap.smul_apply, ContinuousMap.integral_apply (integrable_inverseWatsonProductProfile q hP),
    kProfile_apply _ hP r, doubleOrderCoordinate_apply, spectralOrder_double]
  simp_rw [inverseWatsonProductProfile_apply q hP]
  have hi := inverse_watson_product (spectralOrder (q r)) hP
  have hr := congrArg (fun z : ℂ => Complex.reCLM z) hi
  rw [map_smul, ← Complex.reCLM.integral_comp_comm (integrable_inverseWatson_product (spectralOrder (q r)) hP)] at hr
  exact hr

end

end Erdos287.KuznetsovRadial
