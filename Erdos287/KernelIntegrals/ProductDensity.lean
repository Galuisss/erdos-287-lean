import Erdos287.KernelIntegrals.Rectangle

namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

theorem rectangleMeasure_eq_withDensity {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k) :
    rectangleMeasure ι k =
      (boxMeasure ι k 1).withDensity (fun y ↦ ENNReal.ofReal (∏ i, density k (y i))) := by
  let := coordMeasure_probability hk
  unfold rectangleMeasure boxMeasure
  simp only [one_mul]
  apply Measure.pi_eq
  intro s hs
  have hi : ∀ i : ι, Integrable (density k)
      ((volume.restrict (Ioc 0 (k - 1))).restrict (s i)) :=
    fun _ ↦ ((integrable_g_sq hk.le).1.div_const (mass k)).restrict
  have hp : Integrable (fun y : ι → ℝ ↦ ∏ i, density k (y i))
      (Measure.pi fun i ↦ (volume.restrict (Ioc 0 (k - 1))).restrict (s i)) :=
    Integrable.fintype_prod hi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hp
      (Filter.Eventually.of_forall fun y ↦ Finset.prod_nonneg fun _ _ ↦ density_nonneg hk _),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ integral_nonneg (density_nonneg hk))]
  apply Finset.prod_congr rfl
  intro i _
  rw [coordMeasure, withDensity_apply _ (hs i),
    ← ofReal_integral_eq_lintegral_ofReal (hi i)
      (Filter.Eventually.of_forall (density_nonneg hk))]

theorem rectangleMeasure_real_eq_integral {ι : Type*} [Fintype ι] {k : ℝ} (hk : 1 < k)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    (rectangleMeasure ι k).real s =
      (∫ y in s, rectangleTensor 1 y ^ 2 ∂boxMeasure ι k 1) / mass k ^ Fintype.card ι := by
  rw [rectangleMeasure_eq_withDensity hk]
  have hm : Measurable (fun y : ι → ℝ ↦ ENNReal.ofReal (∏ i, density k (y i))) := by
    unfold density g
    fun_prop
  rw [withDensity_real_apply_eq_integral hm.aemeasurable]
  · simp_rw [ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun _ _ ↦ density_nonneg hk _), density,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Finset.prod_pow]
    rw [integral_div]
    congr 2
    ext y
    simp [rectangleTensor]
  · exact Filter.Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top
  · exact hs.nullMeasurableSet

theorem retained_rectangle_integral_ge {ι : Type*} [Fintype ι] {k δ : ℝ}
    (hk : 1 < k) (hδ : 0 < δ) (hcard : (Fintype.card ι : ℝ) ≤ k) :
    (1 - 324 / (Real.log k) ^ 2) * mass k ^ Fintype.card ι ≤
      ∫ y in {y | coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20},
        rectangleTensor 1 y ^ 2 ∂boxMeasure ι k 1 := by
  have hs : MeasurableSet {y : ι → ℝ | coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20} := by
    exact measurableSet_le (by unfold coordinateSum; fun_prop) measurable_const
  have h := rectangular_retained_mass_ge hk hδ hcard
  rw [rectangleMeasure_real_eq_integral hk hs] at h
  exact (le_div_iff₀ (pow_pos (mass_pos hk) _)).mp h

end

end Erdos287.KernelIntegrals
