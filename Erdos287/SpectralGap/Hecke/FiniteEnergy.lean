module

public import Erdos287.MaassPoincare.PeriodizationEnergy.Pointwise

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare

noncomputable section

lemma effective_coordinateSmooth {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (g : effectiveModular) : CoordinateSmooth (fun z => F (g • z)) := by
  simpa only [effectiveRepresentative_smul] using hF.mobius (effectiveRepresentative g)

lemma energy_effective {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (g : effectiveModular) (z : UpperHalfPlane) :
    PeriodizationEnergy.energy (fun w => F (g • w)) z = PeriodizationEnergy.energy F (g • z) := by
  have he := dirichletDensity_mobius (effectiveRepresentative g) z
    ((hF _).differentiableAt (by simp)) ((hF _).differentiableAt (by simp))
  simpa only [PeriodizationEnergy.energy, effectiveRepresentative_smul] using congrArg Complex.re he

/-- Finite intrinsic Dirichlet-energy suppression by the actual summand energies. -/
theorem energy_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → UpperHalfPlane → ℂ)
    (hf : ∀ i ∈ s, CoordinateSmooth (f i)) (z : UpperHalfPlane) :
    PeriodizationEnergy.energy (fun w => ∑ i ∈ s, f i w) z ≤
      (s.card : ℝ) * ∑ i ∈ s, PeriodizationEnergy.energy (f i) z := by
  let L := fun i => coordinateDerivative (f i) z
  have hgrad : coordinateDerivative (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, L i :=
    coordinateDerivative_finset_sum s f z (fun i hi => (hf i hi z).differentiableAt (by simp))
  have hs : (∑ i ∈ s, PeriodizationEnergy.energy (f i) z) = z.im ^ 2 *
      ((∑ i ∈ s, ‖L i 1‖ ^ 2) + ∑ i ∈ s, ‖L i Complex.I‖ ^ 2) := by
    simp_rw [PeriodizationEnergy.energy_eq]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [PeriodizationEnergy.energy_eq, hgrad]
  simp only [sum_apply]
  calc
    _ ≤ z.im ^ 2 * ((s.card : ℝ) * (∑ i ∈ s, ‖L i 1‖ ^ 2) +
        (s.card : ℝ) * ∑ i ∈ s, ‖L i Complex.I‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (PeriodizationEnergy.norm_sum_sq_le_card_sum_sq s (fun i => L i 1))
        (PeriodizationEnergy.norm_sum_sq_le_card_sum_sq s (fun i => L i Complex.I))) (sq_nonneg _)
    _ = _ := by rw [hs]; ring

end

end Erdos287.SpectralGap.Hecke
