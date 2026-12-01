import Erdos287.RootDistributionReduction.ModerateTypeI.Lengths
import Erdos287.RootDistributionReduction.RetainedFamily

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26

/-- The literal root column, with only its arithmetic-function coefficient removed. -/
def unitHBRootKernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q aux : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    hbUnitCenteredRootBox (retainedAuxiliaryRoots A e aux)
      (fun a ↦ (retainedRootCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux a h.2.1 : ℂ))
      Q (fun a ↦ canonicalPrimeResidue A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1)
      σ block j box X Y
  else 0

theorem actualUnitRootHBBox_eq_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (q aux : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    actualUnitRootHBBox A e N hN f q aux σ block j box X Y =
      squarefreeArithmeticFactor f q * unitHBRootKernel A e N hN q aux σ block j box X Y := by
  classical
  unfold actualUnitRootHBBox unitHBRootKernel
  split_ifs with h
  · simp only [hbUnitCenteredRootBox, retainedRootWFWeight, mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  · exact (mul_zero _).symm

def unitHBKernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y q : ℕ) : ℂ :=
  ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
    unitHBRootKernel A e N hN q aux σ block j box X Y

theorem actualUnitHBBox_eq_weighted_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    actualUnitHBBox A e N hN f σ block j box X Y =
      weightedRemainder (typeIWFCarrier N) (unitHBKernel A e N hN σ block j box X Y)
        (squarefreeArithmeticFactor f) := by
  unfold actualUnitHBBox weightedRemainder unitHBKernel
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [mul_sum]
  exact sum_congr rfl (fun aux haux ↦ actualUnitRootHBBox_eq_kernel A e N hN f q aux σ block j box X Y)

/-- All original large-Γ conditions, including squarefreeness, stay on r*s. -/
def gammaTypeICarrier (N : ℝ) : Finset ℕ := by
  classical
  exact (typeIWFCarrier N ∩ fusedSieveCarrier N).filter fun q ↦
    ⌊N ^ (49 / 100 : ℝ)⌋₊ < q ∧ Squarefree q

theorem gammaTypeICarrier_subset_fused (N : ℝ) : gammaTypeICarrier N ⊆ fusedSieveCarrier N := by
  classical
  intro q hq
  exact (mem_inter.mp (mem_filter.mp hq).1).2

theorem gammaTypeICarrier_subset_typeI (N : ℝ) : gammaTypeICarrier N ⊆ typeIWFCarrier N := by
  classical
  intro q hq
  exact (mem_inter.mp (mem_filter.mp hq).1).1

theorem gammaTypeICarrier_bounds {N : ℝ} (hN : 0 < N) {q : ℕ}
    (hq : q ∈ gammaTypeICarrier N) :
    0 < q ∧ N ^ (49 / 100 : ℝ) < q ∧ (q : ℝ) ≤ N ^ (27 / 50 : ℝ) ∧ Squarefree q := by
  classical
  have hh := mem_filter.mp hq
  have hb := typeIWFCarrier_bounds hN (mem_inter.mp hh.1).1
  exact ⟨hb.1, Nat.lt_of_floor_lt hh.2.1, hb.2, hh.2.2⟩

theorem actualGammaUnitHBBox_eq_weighted_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ block j box X Y =
      weightedRemainder (gammaTypeICarrier N) (unitHBKernel A e N hN σ block j box X Y)
        (actualRhoTwoStageCoefficient A e N hN L R) := by
  classical
  rw [actualUnitHBBox_eq_weighted_kernel, squarefree_gammaLargeCoefficient]
  have he : weightedRemainder (typeIWFCarrier N) (unitHBKernel A e N hN σ block j box X Y)
      (gammaLargeCoefficient A e N hN L R) =
      weightedRemainder (gammaTypeICarrier N) (unitHBKernel A e N hN σ block j box X Y)
        (gammaLargeCoefficient A e N hN L R) := by
    unfold weightedRemainder
    symm
    apply sum_subset (gammaTypeICarrier_subset_typeI N)
    intro q hq hnot
    have hz : gammaLargeCoefficient A e N hN L R q = 0 := by
      by_contra hn
      have hs := gammaLargeCoefficient_support A e N hN L R hn
      exact hnot (mem_filter.mpr ⟨mem_inter.mpr ⟨hq, (mem_filter.mp hs.1).1⟩,
        (mem_filter.mp hs.1).2, hs.2⟩)
    rw [hz, zero_mul]
  rw [he]
  unfold weightedRemainder
  apply sum_congr rfl
  intro q hq
  rw [gammaLargeCoefficient_apply, ite_eq_left (mem_filter.mp hq).2.1]

end

end Erdos287.PairPrimeMoment
