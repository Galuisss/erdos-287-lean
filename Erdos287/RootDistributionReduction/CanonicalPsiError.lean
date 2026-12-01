import Erdos287.RootDistributionReduction.CanonicalRootUnits
import Erdos287.WeightedBV

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset Erdos287.BombieriVinogradov
open _root_.BombieriVinogradov.WeightedBombieriVinogradov

def canonicalRootClassPsiError {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ) [NeZero q]
    (hcop : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : q.Coprime (preSieveModulus U A.modulus * aux)) (X : ℝ) : ℝ :=
  let Q := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)
  ∑ a ∈ retainedAuxiliaryRoots A e aux, retainedRootCoefficient A U e lam aux a hcop *
    (psiProgression ⌊X⌋₊ Q (canonicalPrimeResidue A U e aux q a hcop hmain : ZMod Q) - X / (Q.totient : ℝ))

theorem canonicalRootClassPsiError_abs_le {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ) [NeZero q]
    (haux : 0 < aux) (hcop : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : q.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime q) (X : ℝ) :
    |canonicalRootClassPsiError A U e lam aux q hcop hmain X| ≤
      (∑ a ∈ retainedAuxiliaryRoots A e aux, |retainedRootCoefficient A U e lam aux a hcop|) *
        progressionDiscrepancy X (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)) := by
  classical
  let Q := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)
  have hQ : 0 < Q := Nat.mul_pos (A.primeSlopes_pos _)
    (Nat.mul_pos (Nat.mul_pos (preSieveModulus_pos _ _) haux) (NeZero.pos q))
  letI : NeZero Q := ⟨hQ.ne'⟩
  unfold canonicalRootClassPsiError
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a ∈ retainedAuxiliaryRoots A e aux, |retainedRootCoefficient A U e lam aux a hcop| * progressionDiscrepancy X Q := by
      apply sum_le_sum
      intro a ha
      rw [abs_mul]
      have hc := canonicalPrimeResidue_coprime A U e aux q a hcop hmain hslope ha
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime _ Q).mpr hc
      have hres := WeightedBV.residue_error_le_discrepancy X Q u
      rw [hu] at hres
      exact mul_le_mul_of_nonneg_left hres (abs_nonneg _)
    _ = _ := (sum_mul _ _ _).symm

end

end Erdos287.PairPrimeMoment
