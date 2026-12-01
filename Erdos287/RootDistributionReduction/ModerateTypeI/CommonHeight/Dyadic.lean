import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Actual
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Intervals

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment FactorableUpper
open scoped SchwartzMap

attribute [local irreducible] sieveDimension M26 DICutoff.order

def typeIDyadicPrimeModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux mainBlock : ℕ) : ℕ :=
  gammaAuxModulus A e aux * 2 ^ (mainBlock + 1)

def typeIDyadicFirstHeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N M : ℝ) (aux mainBlock : ℕ) : ℝ :=
  typeIPowerHeight N M (typeIDyadicPrimeModulus A e aux mainBlock)

theorem canonicalPrimeModulus_le_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (S : Finset ℕ) (aux mainBlock q : ℕ)
    (hq : q ∈ dyadicSlice S mainBlock) :
    A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1)) ≤
        typeIDyadicPrimeModulus A e aux mainBlock := by
  have hi := (mem_filter.mp hq).2
  have hu : q ≤ 2 ^ (mainBlock + 1) := by
    have hh := (lt_dyadicUpper q).le
    simpa only [hi, dyadicUpper] using hh
  have he : A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1)) =
        gammaAuxModulus A e aux * q := by
    unfold gammaAuxModulus combinedBVModulus
    ring
  rw [he]
  exact Nat.mul_le_mul_left _ hu

theorem actualUnitLabelCommonTruncation_dyadic_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hMN : M ≤ N ^ (3 : ℕ))
    (ψ : 𝓢(ℝ, ℂ)) (B v : ℕ) (hψ : ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ x = 0)
    (hder : M ^ DICutoff.order * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) ≤
      M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18))
    (f : ArithmeticFunction ℂ) (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (aux mainBlock q : ℕ) (hq : q ∈ dyadicSlice (typeIWFCarrier N) mainBlock) :
    ‖(∑ u ∈ Icc 0 B, ψ u * actualUnitLabelShortRow A e N hN f 1 aux q {1} (fun _ ↦ 1) (u * v)) -
      actualUnitLabelCommonTruncation A e N hN f ψ (typeIDyadicFirstHeight A e N M aux mainBlock) aux q v‖ ≤
        N ^ (-96 : ℝ) :=
  actualUnitLabelCommonTruncation_tail_M26 A e hD hN hM hMN ψ B v hψ hder le_rfl f hf aux q
    (mem_filter.mp hq).1 (by exact_mod_cast canonicalPrimeModulus_le_dyadic A e _ aux mainBlock q hq)

theorem actualUnitLabelJointDyadicTruncation_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i X Z B v : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hZB : Z ≤ B) (hv : 0 < v) (hMv : M * v ≤ Y)
    (f : ArithmeticFunction ℂ) (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (aux mainBlock q : ℕ) (hq : q ∈ dyadicSlice (typeIWFCarrier N) mainBlock) :
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖(∑ u ∈ Icc 0 B, ψ u * actualUnitLabelShortRow A e N hN f 1 aux q {1} (fun _ ↦ 1) (u * v)) -
      actualUnitLabelCommonTruncation A e N hN f ψ (typeIDyadicFirstHeight A e N M aux mainBlock) aux q v‖ ≤
        N ^ (-96 : ℝ) := by
  intro ψ
  apply actualUnitLabelCommonTruncation_dyadic_tail_M26 A e hD hN (by exact_mod_cast (show 0 < M by omega))
    ((show (M : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) by exact_mod_cast (show M ≤ 2 * M - 1 by omega)).trans hR)
    ψ B v
  · exact typeIJointSchwartz_finite_nat_support DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega))
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) hY) j i (M - 1) (2 * M - 1) X Z B v (by omega) hZB hv
  · apply typeIJointSchwartz_high_l1_M26 hN M Y hM hY j i hR X Z v
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hMv
  · exact hf
  · exact hq

end

end Erdos287.PairPrimeMoment
