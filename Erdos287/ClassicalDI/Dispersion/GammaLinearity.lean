import Erdos287.ClassicalDI.Dispersion.GammaDyadic
import Erdos287.ClassicalDI.SieveModel.FamilyExpansion

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Erdos287.FactorableUpper.rosserFamilyCoefficient

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 2048

theorem hbUnitCenteredRootBox_const_mul {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) (z : ℂ) :
    hbUnitCenteredRootBox S (fun a => z * C a) q c σ₀ block j box X Y =
      z * hbUnitCenteredRootBox S C q c σ₀ block j box X Y := by
  unfold hbUnitCenteredRootBox
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  ring

def actualRootHBKernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (q aux : ℕ) (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ := by
  classical
  exact if h : poissonLabelGood A e N 1 aux q then
    let Q := A.primeSlopes (e (.inl 0)) * (modulus A * aux * q)
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero)
      (by simpa only [mul_one] using h.2.2.2.1)).ne'⟩
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    hbUnitCenteredRootBox (retainedAuxiliaryRoots A e aux)
      (fun a => (retainedRootCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) aux a h.2.1 : ℂ))
      Q (fun a => canonicalPrimeResidue A preCutoff e aux q a h.2.1
        (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1)) σ₀ block j box X Y
  else 0

theorem actualUnitRootHBBox_eq_factor {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (q aux : ℕ) (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    actualUnitRootHBBox A e N hN f q aux σ₀ block j box X Y =
      squarefreeArithmeticFactor f q * actualRootHBKernel A e N hN q aux σ₀ block j box X Y := by
  classical
  unfold actualUnitRootHBBox actualRootHBKernel
  split_ifs with h
  · letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) * (modulus A * aux * q)
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero)
      (by simpa only [mul_one] using h.2.2.2.1)).ne'⟩
    let C : ℕ → ℂ := fun a =>
      (retainedRootCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) aux a h.2.1 : ℂ)
    let c : ℕ → ℕ := fun a => canonicalPrimeResidue A preCutoff e aux q a h.2.1
      (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1)
    change hbUnitCenteredRootBox (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux q h.2.1)
      Q c σ₀ block j box X Y =
      squarefreeArithmeticFactor f q * hbUnitCenteredRootBox (retainedAuxiliaryRoots A e aux) C Q c σ₀ block j box X Y
    have hw : retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux q h.2.1 =
        fun a => squarefreeArithmeticFactor f q * C a := by
      funext a
      exact mul_comm _ _
    rw [hw]
    exact hbUnitCenteredRootBox_const_mul _ C Q c σ₀ block j box X Y (squarefreeArithmeticFactor f q)
  · exact (mul_zero _).symm

theorem squarefreeArithmeticFactor_sum_smul {ι : Type*} (T : Finset ι) (c : ι → ℂ)
    (w : ι → ArithmeticFunction ℂ) (q : ℕ) :
    squarefreeArithmeticFactor (∑ t ∈ T, c t • w t) q =
      ∑ t ∈ T, c t * squarefreeArithmeticFactor (w t) q := by
  simp only [squarefreeArithmeticFactor_apply]
  by_cases hq : Squarefree q
  · simp only [hq, ite_true, Erdos287.FactorableUpper.arithmetic_sum_apply, ArithmeticFunction.smul_map, smul_eq_mul]
  · simp only [hq, ite_false, mul_zero, sum_const_zero]

theorem actualUnitRootHBBox_sum_smul {ι : Type*} (T : Finset ι) (c : ι → ℂ)
    (w : ι → ArithmeticFunction ℂ) {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (q aux : ℕ) (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    actualUnitRootHBBox A e N hN (∑ t ∈ T, c t • w t) q aux σ₀ block j box X Y =
      ∑ t ∈ T, c t * actualUnitRootHBBox A e N hN (w t) q aux σ₀ block j box X Y := by
  simp only [actualUnitRootHBBox_eq_factor, squarefreeArithmeticFactor_sum_smul, sum_mul, mul_assoc]

theorem gammaDyadicUnitHBBox_sum_smul {ι : Type*} (T : Finset ι) (c : ι → ℂ)
    (w : ι → ArithmeticFunction ℂ) {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    gammaDyadicUnitHBBox A e N hN (∑ t ∈ T, c t • w t) σ₀ auxBlock mainBlock block j box X Y =
      ∑ t ∈ T, c t * gammaDyadicUnitHBBox A e N hN (w t) σ₀ auxBlock mainBlock block j box X Y := by
  unfold gammaDyadicUnitHBBox
  simp only [actualUnitRootHBBox_sum_smul]
  rw [sum_rotate_three]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum]
  apply sum_congr rfl
  intro aux haux
  rw [mul_sum]

end
end Erdos287.ClassicalDI.Dispersion
