import Erdos287.KernelIntegrals.OneDimensional
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory ProbabilityTheory Set

def coordMeasure (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 (k - 1))).withDensity (fun y ↦ ENNReal.ofReal (density k y))

lemma measurable_density (k : ℝ) : Measurable (density k) := by
  unfold density g
  fun_prop

lemma density_nonneg {k : ℝ} (hk : 1 < k) (y : ℝ) : 0 ≤ density k y :=
  div_nonneg (sq_nonneg _) (mass_pos hk).le

theorem coordMeasure_probability {k : ℝ} (hk : 1 < k) :
    IsProbabilityMeasure (coordMeasure k) := by
  have hi : Integrable (density k) (volume.restrict (Ioc 0 (k - 1))) :=
    (integrable_g_sq hk.le).1.div_const (mass k)
  constructor
  rw [coordMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (density_nonneg hk))]
  rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ k - 1),
    integral_density hk]
  norm_num

theorem integral_coordMeasure {k : ℝ} (hk : 1 < k) (f : ℝ → ℝ) :
    (∫ y, f y ∂coordMeasure k) = ∫ y in 0..k - 1, density k y * f y := by
  rw [coordMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_density k).ennreal_ofReal]
  · simp_rw [ENNReal.toReal_ofReal (density_nonneg hk _), smul_eq_mul]
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ k - 1)]
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

theorem mean_coordMeasure {k : ℝ} (hk : 1 < k) :
    (∫ y, y ∂coordMeasure k) = Real.log k / mass k - 1 := by
  rw [integral_coordMeasure hk]
  simpa [mul_comm] using mean_density hk

theorem secondMoment_coordMeasure {k : ℝ} (hk : 1 < k) :
    (∫ y, y ^ 2 ∂coordMeasure k) ≤ k := by
  rw [integral_coordMeasure hk]
  simpa [mul_comm] using secondMoment_density_le hk

theorem integrable_coordMeasure {k : ℝ} (hk : 1 < k) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (k - 1))) : Integrable f (coordMeasure k) := by
  rw [coordMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_density k).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg hk _), smul_eq_mul]
  exact (((((continuousOn_g hk.le).pow 2).div_const (mass k)).mul hf).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self

theorem memLp_coordMeasure {k : ℝ} (hk : 1 < k) : MemLp id 2 (coordMeasure k) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  exact integrable_coordMeasure hk (continuousOn_id.pow 2)

theorem variance_coordMeasure_le {k : ℝ} (hk : 1 < k) :
    variance id (coordMeasure k) ≤ k := by
  let := coordMeasure_probability hk
  exact (variance_le_expectation_sq measurable_id.aestronglyMeasurable).trans
    (secondMoment_coordMeasure hk)

theorem mean_coordMeasure_le_log {k : ℝ} (hk : 1 < k) :
    (∫ y, y ∂coordMeasure k) ≤ Real.log k := by
  rw [mean_coordMeasure hk]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < k by linarith)
  have hkn : k ≠ 0 := ne_of_gt (by linarith : 0 < k)
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ (mass_pos hk)).mpr
  dsimp [mass]
  field_simp
  nlinarith

/-- The independent coordinate law for any finite set of retained coordinates. -/
def rectangleMeasure (ι : Type*) [Fintype ι] (k : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ coordMeasure k

def coordinateSum {ι : Type*} [Fintype ι] (h : ℝ) (y : ι → ℝ) : ℝ :=
  h * ∑ i, y i

theorem rectangleMeasure_probability {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) :
    IsProbabilityMeasure (rectangleMeasure ι k) := by
  let := coordMeasure_probability hk
  unfold rectangleMeasure
  infer_instance

theorem memLp_eval {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) (i : ι) :
    MemLp (fun y : ι → ℝ ↦ y i) 2 (rectangleMeasure ι k) := by
  let := coordMeasure_probability hk
  exact (memLp_coordMeasure hk).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ coordMeasure k) i)

theorem memLp_coordinateSum {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) (h : ℝ) :
    MemLp (coordinateSum (ι := ι) h) 2 (rectangleMeasure ι k) := by
  exact (memLp_finsetSum Finset.univ (fun i _ ↦ memLp_eval hk i)).const_mul h

theorem mean_coordinateSum {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) (h : ℝ) :
    (∫ y, coordinateSum (ι := ι) h y ∂rectangleMeasure ι k) =
      h * Fintype.card ι * (Real.log k / mass k - 1) := by
  let := coordMeasure_probability hk
  let := rectangleMeasure_probability (ι := ι) hk
  unfold coordinateSum
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦ (memLp_eval hk i).integrable (by norm_num))]
  simp only [rectangleMeasure, integral_eval, mean_coordMeasure hk, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem variance_coordinateSum_le {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) (h : ℝ) :
    variance (coordinateSum (ι := ι) h) (rectangleMeasure ι k) ≤
      h ^ 2 * Fintype.card ι * k := by
  let := coordMeasure_probability hk
  have heq : (fun y : ι → ℝ ↦ ∑ i, y i) = ∑ i : ι, (fun y : ι → ℝ ↦ id (y i)) := by
    ext y
    simp
  unfold coordinateSum
  rw [variance_const_mul, rectangleMeasure, heq,
    variance_sum_pi (fun _ : ι ↦ memLp_coordMeasure hk)]
  calc
    h ^ 2 * ∑ _ : ι, variance id (coordMeasure k) ≤ h ^ 2 * ∑ _ : ι, k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ variance_coordMeasure_le hk)
        (sq_nonneg _)
    _ = h ^ 2 * Fintype.card ι * k := by simp; ring

def kernelScale (k δ : ℝ) : ℝ := 9 * δ / (10 * k * Real.log k)

lemma kernelScale_pos {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) : 0 < kernelScale k δ := by
  unfold kernelScale
  positivity [Real.log_pos hk]

theorem mean_scaledSum_le {ι : Type*} [Fintype ι] {k δ : ℝ}
    (hk : 1 < k) (hδ : 0 < δ) (hcard : (Fintype.card ι : ℝ) ≤ k) :
    (∫ y, coordinateSum (kernelScale k δ) y ∂rectangleMeasure ι k) ≤ 9 * δ / 10 := by
  have hl := Real.log_pos hk
  have hh := kernelScale_pos hk hδ
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  calc
    _ = kernelScale k δ * Fintype.card ι * (∫ y, y ∂coordMeasure k) := by
      rw [mean_coordinateSum hk, mean_coordMeasure hk]
    _ ≤ kernelScale k δ * Fintype.card ι * Real.log k :=
      mul_le_mul_of_nonneg_left (mean_coordMeasure_le_log hk) (mul_nonneg hh.le hn)
    _ ≤ kernelScale k δ * k * Real.log k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hh.le) hl.le
    _ = 9 * δ / 10 := by
      unfold kernelScale
      field_simp

theorem variance_scaledSum_le {ι : Type*} [Fintype ι] {k δ : ℝ}
    (hk : 1 < k) (hδ : 0 < δ) (hcard : (Fintype.card ι : ℝ) ≤ k) :
    variance (coordinateSum (kernelScale k δ)) (rectangleMeasure ι k) ≤
      81 * δ ^ 2 / (100 * (Real.log k) ^ 2) := by
  have hl := Real.log_pos hk
  have hk0 : 0 < k := by linarith
  calc
    _ ≤ (kernelScale k δ) ^ 2 * Fintype.card ι * k := variance_coordinateSum_le hk _
    _ ≤ (kernelScale k δ) ^ 2 * k * k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard (sq_nonneg _)) hk0.le
    _ = 81 * δ ^ 2 / (100 * (Real.log k) ^ 2) := by
      unfold kernelScale
      field_simp
      ring

/-- Chebyshev controls the actual product-law mass outside the retained simplex. -/
theorem rectangular_loss_le {ι : Type*} [Fintype ι] {k δ : ℝ}
    (hk : 1 < k) (hδ : 0 < δ) (hcard : (Fintype.card ι : ℝ) ≤ k) :
    rectangleMeasure ι k {y | 19 * δ / 20 < coordinateSum (kernelScale k δ) y} ≤
      ENNReal.ofReal (324 / (Real.log k) ^ 2) := by
  let := rectangleMeasure_probability (ι := ι) hk
  have hmean := mean_scaledSum_le hk hδ hcard
  have hvar := variance_scaledSum_le hk hδ hcard
  have hl := Real.log_pos hk
  calc
    _ ≤ rectangleMeasure ι k {y | δ / 20 ≤ |coordinateSum (kernelScale k δ) y -
        ∫ z, coordinateSum (kernelScale k δ) z ∂rectangleMeasure ι k|} := by
      apply measure_mono
      intro y hy
      change 19 * δ / 20 < coordinateSum (kernelScale k δ) y at hy
      exact (show δ / 20 ≤ coordinateSum (kernelScale k δ) y -
        ∫ z, coordinateSum (kernelScale k δ) z ∂rectangleMeasure ι k by
          linarith).trans (le_abs_self _)
    _ ≤ ENNReal.ofReal (variance (coordinateSum (kernelScale k δ)) (rectangleMeasure ι k) /
        (δ / 20) ^ 2) :=
      meas_ge_le_variance_div_sq (memLp_coordinateSum hk _) (by positivity)
    _ ≤ ENNReal.ofReal (324 / (Real.log k) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (81 * δ ^ 2 / (100 * (Real.log k) ^ 2)) / (δ / 20) ^ 2 :=
          div_le_div_of_nonneg_right hvar (sq_nonneg _)
        _ = 324 / (Real.log k) ^ 2 := by field_simp; ring

theorem kernelScale_sieve : kernelScale sieveDimension sieveDelta = sieveKernelH := rfl

theorem rectangular_retained_mass_ge {ι : Type*} [Fintype ι] {k δ : ℝ}
    (hk : 1 < k) (hδ : 0 < δ) (hcard : (Fintype.card ι : ℝ) ≤ k) :
    1 - 324 / (Real.log k) ^ 2 ≤
      (rectangleMeasure ι k).real {y | coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20} := by
  let := rectangleMeasure_probability (ι := ι) hk
  have hm : MeasurableSet {y : ι → ℝ | 19 * δ / 20 < coordinateSum (kernelScale k δ) y} := by
    unfold coordinateSum
    exact measurableSet_lt measurable_const (by fun_prop)
  have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top)
    (rectangular_loss_le hk hδ hcard)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  have hc := probReal_compl_eq_one_sub (μ := rectangleMeasure ι k) hm
  have heq : {y : ι → ℝ | 19 * δ / 20 < coordinateSum (kernelScale k δ) y}ᶜ =
      {y | coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20} := by
    ext y
    simp
  rw [heq] at hc
  dsimp only [Measure.real] at hc ⊢
  linarith

theorem sieve_rectangular_loss_le {ι : Type*} [Fintype ι]
    (hcard : (Fintype.card ι : ℝ) ≤ sieveDimension) :
    rectangleMeasure ι sieveDimension {y | 19 * sieveDelta / 20 < coordinateSum sieveKernelH y} ≤
      ENNReal.ofReal (324 / sieveLambda ^ 2) := by
  have hk : (1 : ℝ) < sieveDimension := by
    have h := sieveDimension_ge_26
    exact_mod_cast (by omega : 1 < sieveDimension)
  exact rectangular_loss_le hk (by norm_num [sieveDelta]) hcard

end

end Erdos287.KernelIntegrals
