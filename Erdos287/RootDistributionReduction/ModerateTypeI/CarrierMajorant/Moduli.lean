import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.CompleteSquares
import Erdos287.RootDistributionReduction.DoubleRootModuli

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment

attribute [local irreducible] sieveDimension M26

def unitCarrierPeriodFactor {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux r₁ r₂ : ℕ) : ℕ :=
  (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) * Nat.lcm r₁ r₂

theorem canonicalUnitPair_lcm_complete_c {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux r₁ r₂ c : ℕ) :
    Nat.lcm
      (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r₁ * c)))
      (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r₂ * c))) =
        unitCarrierPeriodFactor A e aux r₁ r₂ * c := by
  rw [canonical_double_lcm, Nat.lcm_mul_left]
  unfold unitCarrierPeriodFactor
  ring

theorem canonicalUnitPair_gcd_complete_c {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux r₁ r₂ c : ℕ) :
    Nat.gcd
      (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r₁ * c)))
      (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r₂ * c))) =
        (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * Nat.gcd r₁ r₂) * c := by
  rw [canonical_double_gcd, Nat.gcd_mul_left]
  ring

theorem unitCarrier_coprime_period {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux r₁ r₂ c : ℕ)
    (hc : c.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂)) :
    c.Coprime (unitCarrierPeriodFactor A e aux r₁ r₂) := by
  have hp := Nat.coprime_mul_iff_right.mp hc
  have hwa := Nat.coprime_mul_iff_right.mp hp.1
  have hw := Nat.coprime_mul_iff_right.mp hwa.1
  have hA : c.Coprime (A.primeSlopes (e (.inl 0))) :=
    (coprime_of_prime_support hw.1 (fun p hprime hdiv ↦
      slope_prime_dvd_preSieve A (preSieveCutoff sieveDimension) (e (.inl 0)) hprime hdiv)).symm
  have hL : c.Coprime (Nat.lcm r₁ r₂) := hp.2.of_dvd_right (Nat.lcm_dvd_mul _ _)
  exact ((hA.mul_right hw.1).mul_right hw.2).mul_right hL

theorem unitCarrierPeriodFactor_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux r₁ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    unitCarrierPeriodFactor A e aux r₁ r₂ ≤
      (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) * (r₁ * r₂) := by
  exact Nat.mul_le_mul_left _ (Nat.lcm_le_mul hr₁ hr₂)

end

end Erdos287.PairPrimeMoment
