import Erdos287.KuznetsovRadial.KProfile

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

/-- The genuine physical K profile, including the standard square-root height factor. -/
def whittakerProfile (p : C(KSpace, ℝ)) (a y : ℝ) : C(KSpace, ℝ) :=
  y ^ (1 / 2 : ℝ) • kProfile p (a * y)

def whittakerFirstProfile (p : C(KSpace, ℝ)) (a y : ℝ) : C(KSpace, ℝ) :=
  y ^ (1 / 2 : ℝ) • ((1 / (2 * y) : ℝ) • kProfile p (a * y) + a • kFirstProfile p (a * y))

def whittakerSecondProfile (p : C(KSpace, ℝ)) (a y : ℝ) : C(KSpace, ℝ) :=
  y ^ (1 / 2 : ℝ) • ((-1 / (4 * y ^ 2) : ℝ) • kProfile p (a * y) +
    (a / y : ℝ) • kFirstProfile p (a * y) + a ^ 2 • kSecondProfile p (a * y))

lemma whittakerProfile_apply (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (r : KSpace) :
    whittakerProfile p a y r = Real.sqrt y * (BesselTransform.K (spectralOrder (p r)) (a * y)).re := by
  simp only [whittakerProfile, ContinuousMap.smul_apply, smul_eq_mul, kProfile_apply p (mul_pos ha hy),
    Real.sqrt_eq_rpow]

/-- Strong height differentiation of the genuine physical K profile. -/
theorem hasDerivAt_whittakerProfile (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (whittakerProfile p a) (whittakerFirstProfile p a y) y := by
  have hK := (hasDerivAt_kProfile p (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have hh := (SpectralKernel.hasDerivAt_halfPower hy).smul hK
  change HasDerivAt (fun y => y ^ (1 / 2 : ℝ) • kProfile p (a * y)) _ y
  convert! hh using 1
  ext r
  simp only [whittakerFirstProfile, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Function.comp_apply, mul_one]
  ring

/-- Strong second height differentiation of the genuine physical K profile. -/
theorem hasDerivAt_whittakerFirstProfile (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (whittakerFirstProfile p a) (whittakerSecondProfile p a y) y := by
  have hK := (hasDerivAt_kProfile p (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have hD := (hasDerivAt_kFirstProfile p (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have hQ := ((hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id y).const_mul 2)
    (by positivity : 2 * y ≠ 0)).smul hK
  have hh := (SpectralKernel.hasDerivAt_halfPower hy).smul (hQ.add (hD.const_smul a))
  change HasDerivAt (fun y => y ^ (1 / 2 : ℝ) •
    ((1 / (2 * y) : ℝ) • kProfile p (a * y) + a • kFirstProfile p (a * y))) _ y
  convert! hh using 1
  ext r
  simp only [whittakerSecondProfile, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Function.comp_apply,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Pi.div_apply, id_eq, mul_one]
  field_simp
  ring

/-- The actual radial equation in the Banach algebra of continuous spectral functions. -/
theorem whittakerProfile_equation (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    whittakerSecondProfile p a y = a ^ 2 • whittakerProfile p a y -
      (1 / y ^ 2 : ℝ) • (p * whittakerProfile p a y) := by
  ext r
  have hK := congrArg (fun f : C(KSpace, ℝ) => f r) (kProfile_equation p (mul_pos ha hy))
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply, smul_eq_mul] at hK ⊢
  simp only [whittakerProfile, whittakerSecondProfile, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  have hy0 : y ≠ 0 := hy.ne'
  field_simp
  simp only [mul_comm a y] at hK
  linear_combination 4 * hK

lemma norm_whittakerProfile_le (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ‖whittakerProfile p a y‖ ≤ SpectralKernel.whittaker (profileOrderBound p) a y := by
  rw [whittakerProfile, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
  exact mul_le_mul_of_nonneg_left (norm_kProfile_le p (mul_pos ha hy)) (Real.rpow_nonneg hy.le _)

lemma norm_whittakerFirstProfile_le (p : C(KSpace, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 1 ≤ y) :
    ‖whittakerFirstProfile p a y‖ ≤ SpectralKernel.whittaker (profileOrderBound p) a y +
      a * SpectralKernel.whittaker (profileOrderBound p + 1) a y := by
  have hy0 : 0 < y := by linarith
  have hq : 1 / (2 * y) ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < 2 * y)).mpr (by linarith)
  have hK := norm_kProfile_le p (mul_pos ha hy0)
  have hD := norm_kFirstProfile_le p (mul_pos ha hy0)
  rw [whittakerFirstProfile, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
  calc
    _ ≤ y ^ (1 / 2 : ℝ) * (‖(1 / (2 * y) : ℝ) • kProfile p (a * y)‖ +
        ‖a • kFirstProfile p (a * y)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hy0.le _)
    _ = y ^ (1 / 2 : ℝ) * ((1 / (2 * y)) * ‖kProfile p (a * y)‖ +
        a * ‖kFirstProfile p (a * y)‖) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ha.le]
    _ ≤ y ^ (1 / 2 : ℝ) * (SpectralKernel.K (profileOrderBound p) (a * y) +
        a * SpectralKernel.K (profileOrderBound p + 1) (a * y)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy0.le _)
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hK)
        (mul_le_mul_of_nonneg_left hD ha.le)
    _ = _ := by unfold SpectralKernel.whittaker; ring

/-- Uniform spectral-profile K decay, with the genuine continuous parameter and physical scaling. -/
theorem tendsto_mul_norm_whittakerProfile (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖whittakerProfile p a y‖) atTop (𝓝 0) := by
  have hm : Tendsto (fun y : ℝ => y * SpectralKernel.whittaker (profileOrderBound p) a y)
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using SpectralKernel.tendsto_rpow_mul_whittaker (profileOrderBound p) 1 ha
  apply squeeze_zero' ?_ ?_ hm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact mul_le_mul_of_nonneg_left (norm_whittakerProfile_le p ha (by linarith)) (by linarith)

theorem tendsto_mul_norm_whittakerFirstProfile (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖whittakerFirstProfile p a y‖) atTop (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ => y * SpectralKernel.whittaker (profileOrderBound p) a y)
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using SpectralKernel.tendsto_rpow_mul_whittaker (profileOrderBound p) 1 ha
  have h1 : Tendsto (fun y : ℝ => y * SpectralKernel.whittaker (profileOrderBound p + 1) a y)
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using SpectralKernel.tendsto_rpow_mul_whittaker (profileOrderBound p + 1) 1 ha
  have hm : Tendsto (fun y : ℝ => y * (SpectralKernel.whittaker (profileOrderBound p) a y +
      a * SpectralKernel.whittaker (profileOrderBound p + 1) a y)) atTop (𝓝 0) := by
    convert h0.add (h1.const_mul a) using 1
    · funext y
      ring
    · simp
  apply squeeze_zero' ?_ ?_ hm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact mul_le_mul_of_nonneg_left (norm_whittakerFirstProfile_le p ha hy) (by linarith)

end Erdos287.KuznetsovRadial
