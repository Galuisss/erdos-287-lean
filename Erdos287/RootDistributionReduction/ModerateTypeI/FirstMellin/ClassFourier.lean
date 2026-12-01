import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ClassFourierModel
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

set_option linter.constructorNameAsVariable false
attribute [local irreducible] sieveDimension M26 DICutoff.order ZMod
  retainedRootCoefficient actualAuxiliaryRootMass typeIFirstPrincipalPhase typeIFirstOuterClassPhase
  gammaBeyondBVAuxCarrier preSieveModulus preSieveCutoff

 theorem actualFirstFourierRootClassRow_cauchy_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)]
    (f : ArithmeticFunction ℂ) (d c v : ℕ) (ε : ℤ) (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ) :
    ‖actualFirstFourierRootClassRow A e N hN auxBlock mainBlock aux ha f d c v ε R₀ H₀ C₀ τ a R H‖ ^ 2 ≤
      N ^ (1 / (10 : ℝ) ^ 18) * actualAuxiliaryRootMass A e N hN aux *
        ((((A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) : ℕ) : ℝ) * (min (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) H.card : ℕ)) *
          ∑ α : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux), ∑ β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux),
            ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) α β c
              (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
              (A.primeSlopes (e (.inl 1)) * (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) * v)‖ ^ 2 := by
  classical
  let haux := (combinedBV_auxiliary_data A e N hN
    (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha).2).2.1
  unfold actualFirstFourierRootClassRow
  dsimp only
  have hh := typeIFirstClassFourierSum_cauchy (retainedAuxiliaryRoots A e aux)
    (fun b : ℕ ↦ (retainedRootCoefficient A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux b haux : ℂ)) (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)
    (fun (b : ℕ) (α β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)) ↦ typeIFirstOuterClassPhase A (preSieveCutoff sieveDimension) e aux b haux d c v ε α β)
    (fun b hb α β ↦ (typeIFirstOuterClassPhase_norm A (preSieveCutoff sieveDimension) e aux b haux d c v ε α β).le)
    f d R₀ H₀ C₀ τ a R H c
    (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
    (A.primeSlopes (e (.inl 1)) * (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) * v)
  have hm : (∑ b ∈ retainedAuxiliaryRoots A e aux,
      ‖(retainedRootCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux b haux : ℂ)‖) =
      actualAuxiliaryRootMass A e N hN aux := by
    simp only [actualAuxiliaryRootMass, dite_eq_left haux, Complex.norm_real, Real.norm_eq_abs]
  rw [hm] at hh
  let cF : ℝ := (((A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) : ℕ) : ℝ) * ((min (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) H.card : ℕ) : ℝ)
  let G : ℝ := ∑ α : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux), ∑ β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux), ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) α β c
        (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
        (A.primeSlopes (e (.inl 1)) * (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) * v)‖ ^ 2
  have hcF : 0 ≤ cF := mul_nonneg (Nat.cast_nonneg (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)) (Nat.cast_nonneg (min (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) H.card))
  have hG : 0 ≤ G := sum_nonneg fun (α : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)) hα ↦
    sum_nonneg fun (β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)) hβ ↦ sq_nonneg ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) α β c
        (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
        (A.primeSlopes (e (.inl 1)) * (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) * v)‖
  have hm0 := actualAuxiliaryRootMass_nonneg A e N hN aux
  have hm1 := combinedBV_root_mass_bound A e hN
    (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha).2
  have hb : actualAuxiliaryRootMass A e N hN aux ^ 2 ≤
      N ^ (1 / (10 : ℝ) ^ 18) * actualAuxiliaryRootMass A e N hN aux := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hm1 hm0
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hcF) hG
  have hf := hh.trans hs
  simpa only [cF, G, Nat.cast_mul] using hf

end

end Erdos287.PairPrimeMoment
