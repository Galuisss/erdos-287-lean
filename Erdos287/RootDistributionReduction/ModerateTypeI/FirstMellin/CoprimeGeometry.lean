import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Square
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstPhaseSplit
import Erdos287.RootDistributionReduction.SmoothLabelSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment

attribute [local irreducible] sieveDimension M26

 def typeIFirstNativeFixedLevel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux : ℕ) : ℕ :=
  A.primeSlopes (e (.inl 1)) *
    (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)

 theorem actualPoissonLabelGood_main_coprime_typeIFirstLevel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (s aux r : ℕ)
    (h : actualPoissonLabelGood A e N s aux r) :
    (r * s).Coprime (typeIFirstNativeFixedLevel A e aux) := by
  have hW : (r * s).Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) :=
    h.2.2.2.2.1.of_dvd_right (dvd_mul_right _ _)
  have haux : (r * s).Coprime aux := h.2.2.2.2.1.of_dvd_right (dvd_mul_left _ _)
  have hAi := slope_coprime_of_coprime_preSieve A (preSieveCutoff sieveDimension) (e (.inl 0)) hW
  exact h.2.2.2.2.2.symm.mul_right ((hAi.symm.mul_right hW).mul_right haux)

 theorem actualPoissonScaledPair_native_coprime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (d c aux r₁ r₂ : ℕ)
    (h₁ : actualPoissonLabelGood A e N (d * c) aux (d * r₁))
    (h₂ : actualPoissonLabelGood A e N (d * c) aux (d * r₂)) :
    (typeIFirstNativeFixedLevel A e aux).Coprime (d ^ 2 * r₁ * r₂ * c) := by
  have hc₁ := (actualPoissonLabelGood_main_coprime_typeIFirstLevel A e N _ _ _ h₁).symm
  have hc₂ := (actualPoissonLabelGood_main_coprime_typeIFirstLevel A e N _ _ _ h₂).symm
  simp only [pow_two, Nat.coprime_mul_iff_right] at hc₁ hc₂ ⊢
  tauto

 theorem actualPoissonScaledPair_native_level_modulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (d c aux r₁ r₂ : ℕ)
    (h₁ : actualPoissonLabelGood A e N (d * c) aux (d * r₁))
    (h₂ : actualPoissonLabelGood A e N (d * c) aux (d * r₂)) :
    (typeIFirstNativeFixedLevel A e aux).Coprime (d ^ 2 * r₁ * r₂) ∧
      c.Coprime (typeIFirstNativeFixedLevel A e aux) := by
  have h := actualPoissonScaledPair_native_coprime A e N d c aux r₁ r₂ h₁ h₂
  rw [Nat.coprime_mul_iff_right] at h
  exact ⟨h.1, h.2.symm⟩

end

end Erdos287.PairPrimeMoment
