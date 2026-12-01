import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaPrefixMellinBound
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaPaymentPowers

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order preSieveModulus preSieveCutoff

theorem unitWFCoprimePrefixPrincipalFrequency_profile_payment_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ))
    (H : ℕ → ℕ → ℕ → ℝ) (order : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M)
    (hψ : ∀ v ∈ V, ∀ u : ℝ, ψ v u = DICutoff.schwartzPhi order (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v))))
    (hmass : (∫ s : ℝ, ∫ t : ℝ, typeIFirstJointMellinWeight g₁ g₂ s t) ≤
      N ^ (28 * typeISmoothingExponent + 7 * DITail.omega))
    (hF : ∀ s t : ℝ,
      ‖unitWFCoprimePrefixFrequency e N hN g P T S K D V
        (fun v ↦ β v * star (physicalLogPhase (2 * Real.pi * t) v))
        (fun c aux r v ↦ actualUnitSplitLabelFourierModel A e N hN f order M
          (2 * Real.pi * (s - t)) (H c aux r) c aux r v)‖ ≤
      (1 + |2 * Real.pi * (s - t)|) ^ (12 : ℕ) *
        (N ^ (typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) * N ^ (1 - DispersionExponents.tau / 3))) :
    ‖unitWFCoprimePrefixPrincipalFrequency A e N hN f g P T S K D V β ψ H‖ ≤
      N ^ (1 - DispersionExponents.tau / 4) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hj := unitWFCoprimePrefixPrincipalFrequency_profile_norm_le A e N hN f g P T S K D V hV β ψ H
    order g₁ g₂ hM hψ hF
  apply hj.trans
  calc
    _ ≤ (N ^ (typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) * N ^ (1 - DispersionExponents.tau / 3)) *
        N ^ (28 * typeISmoothingExponent + 7 * DITail.omega) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = N ^ (29 * typeISmoothingExponent + 10 * DITail.omega) * N ^ (1 - DispersionExponents.tau / 3) := by
      simp only [← Real.rpow_add hN0]
      congr 1
      norm_num [DITail.omega]
      ring
    _ ≤ N ^ (100 * typeISmoothingExponent + 1000 * DITail.omega) * N ^ (1 - DispersionExponents.tau / 3) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num [typeISmoothingExponent, DITail.omega])) (Real.rpow_nonneg hN0.le _)
    _ ≤ _ := by
      convert typeIFirstGamma_outer_payment hN1 using 1 <;>
        norm_num [typeISmoothingExponent, DITail.omega, DispersionExponents.tau]

end

end Erdos287.PairPrimeMoment
