import Erdos287.ClassicalDI.TypeI.Smoothing.Joint
import Erdos287.ClassicalDI.TypeI.HBCoefficient
import Erdos287.ClassicalDI.TypeI.Smoothing.GenericBox

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

set_option maxHeartbeats 800000

def actualUnitHBBoxOnPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ :=
  ∑ p ∈ S, Dispersion.actualUnitRootHBBox A e N hN f p.1 p.2 σ block j box X Y

attribute [local irreducible] actualUnitHBBoxOnPairs actualUnitPointOnPairs
  actualUnitLabelPoint actualTypeIJointSharp

theorem actualUnitRootHBBox_eq_points {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (q aux : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    Dispersion.actualUnitRootHBBox A e N hN f q aux σ block j box X Y =
      ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
          (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
            actualUnitLabelPoint A e N hN f q aux (p.1 * p.2) := by
  classical
  unfold Dispersion.actualUnitRootHBBox actualUnitLabelPoint
  by_cases h : Dispersion.poissonLabelGood A e N 1 aux q
  · simp only [dite_eq_left h]
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (modulus A * aux * q)) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero)
        (by simpa only [mul_one] using h.2.2.2.1)).ne'⟩
    simpa only [firstLabelModulus, mul_one] using hbUnitCenteredRootBox_eq_points
      (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux q h.2.1)
      (A.primeSlopes (e (.inl 0)) * (modulus A * aux * q))
      (fun a => canonicalPrimeResidue A preCutoff e aux q a h.2.1
        (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1)) σ block j box X Y
  · simp only [dite_eq_right h, mul_zero, sum_const_zero]

theorem actualUnitHBBoxOnPairs_eq_points {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    actualUnitHBBoxOnPairs A e N hN f S σ block j box X Y =
      ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
          (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
            actualUnitPointOnPairs A e N hN f S (p.1 * p.2) := by
  unfold actualUnitHBBoxOnPairs actualUnitPointOnPairs
  simp_rw [actualUnitRootHBBox_eq_points]
  rw [sum_comm]
  simp only [mul_sum]

theorem actualUnitHBBoxOnPairs_eq_jointSharp {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (X Y : ℕ) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      actualUnitHBBoxOnPairs A e N hN f S σ block j box X Y =
        actualTypeIJointSharp A e N hN f S (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
          (fun u => if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
          (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          (2 ^ box i - 1 : ℕ) (2 ^ (box i + 1) - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block) := by
  obtain ⟨i, hi, hsel, he⟩ := hbTypeI_pairs_eq_jointSharp
    (actualUnitPointOnPairs A e N hN f S) σ block j hj box hI X Y
  refine ⟨i, hi, hsel, ?_⟩
  rw [actualUnitHBBoxOnPairs_eq_points]
  unfold actualTypeIJointSharp
  exact he

end
end Erdos287.ClassicalDI.TypeI
