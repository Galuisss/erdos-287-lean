import Erdos287.SieveModelIntegral.Physical
import Erdos287.ClassicalDI.Moments145.Analytic.Model.Tensor
import Erdos287.ClassicalDI.KernelData.Integrals.Symmetry

/-! The positive-orthant kernel mass equals the project's physical sieve integral. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open MeasureTheory Set Filter Erdos287.KernelIntegrals KernelData.Integrals

theorem positiveOrthantMeasure_eq_restrict {ι : Type*} [Fintype ι] :
    positiveOrthantMeasure ι = volume.restrict (Set.univ.pi fun _ : ι => Ioi (0 : ℝ)) := by
  exact Erdos287.SieveModelIntegral.positiveOrthantMeasure_eq_restrict

theorem physicalKernel_mass_eq_box {k : ℕ} {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    (∫ u : Fin k → ℝ, KernelData.Integrals.physicalKernel k h δ u ^ 2 ∂positiveOrthantMeasure (Fin k)) =
      ∫ u : Fin k → ℝ, KernelData.Integrals.physicalKernel k h δ u ^ 2 ∂boxMeasure (Fin k) (k + 1) h := by
  rw [positiveOrthantMeasure_eq_restrict, KernelData.Integrals.boxMeasure_eq_restrict]
  have hsubset : (Set.univ.pi fun _ : Fin k => Ioc (0 : ℝ) (h * ((k : ℝ) + 1 - 1))) ⊆
      (Set.univ.pi fun _ : Fin k => Ioi (0 : ℝ)) := by
    intro u hu i hi
    exact (hu i hi).1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) hsubset
  intro u hu
  have hpos : ∀ i, 0 < u i := fun i => hu.1 i (Set.mem_univ i)
  have hnot : ¬∀ i, u i ≤ h * ((k : ℝ) + 1 - 1) := by
    intro hle
    exact hu.2 (fun i _ => ⟨hpos i, hle i⟩)
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  have hz : KernelData.Integrals.physicalKernel k h δ u = 0 := KernelData.Integrals.physicalKernel_eq_zero_of_coord_ge k hh δ i
    (by simpa using (lt_of_not_ge hi).le)
  simp [hz]

theorem physicalKernel_mass_eq_scaled_smoothI {k : ℕ} {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    (∫ u : Fin k → ℝ, KernelData.Integrals.physicalKernel k h δ u ^ 2 ∂positiveOrthantMeasure (Fin k)) =
      h ^ k * KernelData.Integrals.smoothI k h δ := by
  rw [physicalKernel_mass_eq_box hh δ]
  simpa only [KernelData.Integrals.physicalKernel, KernelData.Integrals.smoothI, Fintype.card_fin] using
    KernelData.Integrals.integral_box_scaleDown (ι := Fin k) (k + 1) hh
      ((KernelData.Integrals.measurable_smoothGridKernel (ι := Fin k) k h δ).pow_const 2)

theorem smoothMarginal_zero (k n : ℕ) (h δ : ℝ) (y : Fin n → ℝ) :
    KernelData.Integrals.smoothMarginal k h δ 0 n y = KernelData.Integrals.smoothGridKernel k h δ y := by
  let e : (Fin 0 ⊕ Fin n) ≃ Fin n := Equiv.emptySum (Fin 0) (Fin n)
  have heq (x : Fin 0 → ℝ) : Sum.elim x y = fun i => y (e i) := by
    funext i
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i => rfl
  unfold KernelData.Integrals.smoothMarginal
  simp_rw [heq, KernelData.Integrals.smoothGridKernel_equiv e]
  rw [integral_const]
  simp [boxMeasure, measureReal_def]

theorem scaledSmoothMoment_zero (k : ℕ) (δ : ℝ) :
    KernelData.Integrals.scaledSmoothMoment k δ 0 k = kernelScale k δ ^ k * KernelData.Integrals.smoothI k (kernelScale k δ) δ := by
  unfold KernelData.Integrals.scaledSmoothMoment KernelData.Integrals.smoothMoment
  simp_rw [smoothMarginal_zero]
  simp only [mul_zero, add_zero]
  rfl


end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
