import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.JointBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PrefixMellinIntegrable

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order preSieveModulus preSieveCutoff

theorem unitWFCoprimePrefixPrincipalFrequency_profile_norm_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ))
    (H : ℕ → ℕ → ℕ → ℝ) (order : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M B : ℝ} (hM : 0 < M)
    (hψ : ∀ v ∈ V, ∀ u : ℝ, ψ v u = DICutoff.schwartzPhi order (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v))))
    (hF : ∀ s t : ℝ,
      ‖unitWFCoprimePrefixFrequency e N hN g P T S K D V
        (fun v ↦ β v * star (physicalLogPhase (2 * Real.pi * t) v))
        (fun c aux r v ↦ actualUnitSplitLabelFourierModel A e N hN f order M
          (2 * Real.pi * (s - t)) (H c aux r) c aux r v)‖ ≤
      (1 + |2 * Real.pi * (s - t)|) ^ (12 : ℕ) * B) :
    ‖unitWFCoprimePrefixPrincipalFrequency A e N hN f g P T S K D V β ψ H‖ ≤
      B * ∫ s : ℝ, ∫ t : ℝ, typeIFirstJointMellinWeight g₁ g₂ s t := by
  rw [unitWFCoprimePrefixPrincipalFrequency_profile_mellin A e N hN f g P T S K D V hV β ψ H
    order g₁ g₂ hM hψ]
  have hJ := typeIFirstJointMellinWeight_integrable g₁ g₂
  calc
    _ ≤ ∫ p : ℝ × ℝ, typeIFirstJointMellinWeight g₁ g₂ p.1 p.2 * B ∂(volume.prod volume) := by
      apply norm_integral_le_of_norm_le (hJ.mul_const B)
      apply Filter.Eventually.of_forall
      intro p
      rw [norm_mul, productWindowMellinKernel_norm]
      calc
        _ ≤ (‖(𝓕 g₁) p.1‖ * ‖(𝓕 g₂) p.2‖) *
            ((1 + |2 * Real.pi * (p.1 - p.2)|) ^ (12 : ℕ) * B) :=
          mul_le_mul_of_nonneg_left (hF p.1 p.2) (by positivity)
        _ = _ := by unfold typeIFirstJointMellinWeight; ring
    _ = _ := by
      rw [integral_mul_const, integral_prod _ hJ]
      ring

end

end Erdos287.PairPrimeMoment
