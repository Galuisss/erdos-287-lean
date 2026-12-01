import Erdos287.ClassicalDI.KernelData.Integrals.SmoothGrid

namespace Erdos287.ClassicalDI.KernelData.Integrals

noncomputable section

open Erdos287.KernelIntegrals

variable [Profile]

open MeasureTheory Set

theorem boxMeasure_eq_restrict {ι : Type*} [Fintype ι] (k h : ℝ) :
    boxMeasure ι k h = volume.restrict (Set.univ.pi fun _ : ι ↦ Ioc 0 (h * (k - 1))) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

theorem boxMeasure_mono {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b) :
    boxMeasure ι a 1 ≤ boxMeasure ι b 1 := by
  rw [boxMeasure_eq_restrict, boxMeasure_eq_restrict]
  apply Measure.restrict_mono
  · intro y hy i hi
    exact ⟨(hy i hi).1, (hy i hi).2.trans (by simpa using hab)⟩
  · rfl

theorem box_ae_mem {ι : Type*} [Fintype ι] (k : ℝ) :
    ∀ᵐ y ∂boxMeasure ι k 1, ∀ i, 0 < y i ∧ y i ≤ k - 1 := by
  rw [boxMeasure_eq_restrict]
  have h := ae_restrict_mem (μ := volume)
    (MeasurableSet.univ_pi fun _ : ι ↦ measurableSet_Ioc (a := (0 : ℝ)) (b := 1 * (k - 1)))
  filter_upwards [h] with y hy
  intro i
  simpa using hy i (Set.mem_univ i)

theorem integrable_box_of_continuousOn {ι : Type*} [Fintype ι] {k : ℝ} {f : (ι → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc (0 : ι → ℝ) (fun _ ↦ k - 1))) :
    Integrable f (boxMeasure ι k 1) := by
  rw [boxMeasure_eq_restrict]
  apply hf.integrableOn_Icc.mono_set
  intro y hy
  constructor
  · intro i
    exact (hy i (Set.mem_univ i)).1.le
  · intro i
    simpa using (hy i (Set.mem_univ i)).2

theorem integrable_smoothGridKernel {ι : Type*} [Fintype ι] (k : ℕ) (h δ b : ℝ) :
    Integrable (smoothGridKernel (ι := ι) k h δ) (boxMeasure ι b 1) := by
  apply integrable_box_of_continuousOn
  apply (smoothGridKernel_contDiffOn k h δ (n := 0)).continuousOn.mono
  intro y hy i
  exact hy.1 i

theorem integrable_smoothGridKernel_sq {ι : Type*} [Fintype ι] (k : ℕ) (h δ b : ℝ) :
    Integrable (fun y ↦ smoothGridKernel (ι := ι) k h δ y ^ 2) (boxMeasure ι b 1) := by
  apply integrable_box_of_continuousOn
  apply ((smoothGridKernel_contDiffOn k h δ (n := 0)).continuousOn.pow 2).mono
  intro y hy i
  exact hy.1 i

theorem integrable_rectangleTensor_sq {ι : Type*} [Fintype ι] (b : ℝ) :
    Integrable (fun y : ι → ℝ ↦ rectangleTensor 1 y ^ 2) (boxMeasure ι b 1) := by
  apply integrable_box_of_continuousOn
  apply ContinuousOn.pow
  apply continuousOn_finsetProd
  intro i _
  unfold g
  simp only [div_one]
  apply continuousOn_const.div (continuousOn_const.add (continuousOn_apply i _))
  intro y hy
  have := hy.1 i
  change 0 ≤ y i at this
  change 1 + y i ≠ 0
  linarith

def smoothI (k : ℕ) (h δ : ℝ) : ℝ :=
  ∫ y : Fin k → ℝ, smoothGridKernel k h δ y ^ 2 ∂boxMeasure (Fin k) (k + 1) 1

theorem smoothI_upper {k : ℕ} (hk : 0 < k) (h δ : ℝ) :
    smoothI k h δ ≤ mass (k + 1) ^ k := by
  calc
    _ ≤ ∫ y : Fin k → ℝ, rectangleTensor 1 y ^ 2 ∂boxMeasure (Fin k) (k + 1) 1 := by
      apply integral_mono_ae (integrable_smoothGridKernel_sq _ _ _ _)
        (integrable_rectangleTensor_sq _)
      filter_upwards [box_ae_mem (ι := Fin k) (k + 1)] with y hy
      exact pow_le_pow_left₀ (smoothGridKernel_nonneg _ _ _ (fun i ↦ (hy i).1.le))
        (smoothGridKernel_le_rectangle hk h δ (fun i ↦ (hy i).1.le)) 2
    _ = mass (k + 1) ^ k := by
      rw [integral_rectangleTensor_sq (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ k + 1)
        (by norm_num)]
      simp

theorem smoothI_lower {k : ℕ} {δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    (hmargin : 2 * kernelScale k δ * k ≤ δ / 20) :
    (1 - 324 / (Real.log k) ^ 2) * mass k ^ k ≤ smoothI k (kernelScale k δ) δ := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast hk
  have hs : MeasurableSet {y : Fin k → ℝ |
      coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20} :=
    measurableSet_le (by unfold coordinateSum; fun_prop) measurable_const
  calc
    _ ≤ ∫ y in {y : Fin k → ℝ | coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20},
        rectangleTensor 1 y ^ 2 ∂boxMeasure (Fin k) k 1 := by
      simpa using retained_rectangle_integral_ge hkR hδ (by simp : (Fintype.card (Fin k) : ℝ) ≤ k)
    _ = ∫ y in {y : Fin k → ℝ | coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20},
        smoothGridKernel k (kernelScale k δ) δ y ^ 2 ∂boxMeasure (Fin k) k 1 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (box_ae_mem (ι := Fin k) k), ae_restrict_mem hs] with y hy hyr
      congr 1
      symm
      apply smoothGridKernel_eq_rectangle (by omega) (kernelScale_pos hkR hδ).le
      · intro i
        have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.le]; norm_num
        exact ⟨(hy i).1.le, (hy i).2.trans_eq hc.symm⟩
      · simp only [Fintype.card_fin]
        change coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20 at hyr
        linarith
    _ ≤ ∫ y : Fin k → ℝ, smoothGridKernel k (kernelScale k δ) δ y ^ 2
        ∂boxMeasure (Fin k) k 1 := by
      apply setIntegral_le_integral
      · exact integrable_smoothGridKernel_sq _ _ _ _
      · exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    _ ≤ smoothI k (kernelScale k δ) δ := by
      apply integral_mono_measure (boxMeasure_mono (by linarith))
      · exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
      · exact integrable_smoothGridKernel_sq _ _ _ _

end

end Erdos287.ClassicalDI.KernelData.Integrals
