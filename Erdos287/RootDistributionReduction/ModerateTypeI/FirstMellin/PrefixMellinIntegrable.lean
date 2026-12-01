import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PrefixMellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

 theorem finite_label_model_integrable {ι : Type*} (E : Finset ι) (V : Finset ℕ)
    (W : ι → ℂ) (β : ℕ → ℂ) (g₁ g₂ : 𝓢(ℝ, ℂ)) (M : ℝ)
    (G : ι → ℕ → ℝ × ℝ → ℂ)
    (hG : ∀ l ∈ E, ∀ v ∈ V, Integrable (fun p : ℝ × ℝ ↦
      productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 * G l v p) (volume.prod volume)) :
    Integrable (fun p : ℝ × ℝ ↦ productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
      ∑ l ∈ E, W l * ∑ v ∈ V,
        (β v * star (physicalLogPhase (2 * Real.pi * p.2) v)) * G l v p) (volume.prod volume) := by
  have hh := integrable_finsetSum E (fun l hl ↦ integrable_finsetSum V
    (fun v hv ↦ ((hG l hl v hv).const_mul (β v)).const_mul (W l)))
  convert hh using 1
  funext p
  simp only [mul_sum]
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro v hv
  rw [productWindowMellinKernel_short_split g₁ g₂ M (v : ℝ) p.1 p.2]
  ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

 theorem unitWFCoprimePrefixFourierFrequency_integrable {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (H : ℕ → ℕ → ℕ → ℝ)
    (order : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) :
    Integrable (fun p : ℝ × ℝ ↦ productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
      unitWFCoprimePrefixFrequency e N hN g P T S K D V
        (fun v ↦ β v * star (physicalLogPhase (2 * Real.pi * p.2) v))
        (fun s aux r v ↦ actualUnitSplitLabelFourierModel A e N hN f order M
          (2 * Real.pi * (p.1 - p.2)) (H s aux r) s aux r v)) (volume.prod volume) := by
  simp_rw [unitWFCoprimePrefixFrequency_eq_labels]
  apply finite_label_model_integrable
  intro l hl v hv
  exact actualUnitSplitLabelFourierModel_integrable A e N hN f order hM
    (H l.2.2.1 l.2.2.2 l.2.1) l.2.2.1 l.2.2.2 l.2.1 v g₁ g₂

end

end Erdos287.PairPrimeMoment
