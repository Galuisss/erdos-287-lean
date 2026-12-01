import Erdos287.ClassicalDI.Dispersion.UnitHB
import Erdos287.ClassicalDI.Dispersion.RootWeights
import Erdos287.RootDistributionReduction.TypeIActiveWindow

namespace Erdos287.ClassicalDI.TypeI

noncomputable section

open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualTypeILabelRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ := by
  classical
  exact if h : Dispersion.poissonLabelGood A e N short aux r then
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let q := A.primeSlopes (e (.inl 0)) * (modulus A * aux * (r * short))
    letI : NeZero q := ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    hbTypeIRootRow (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
      q (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
      V β σ block j box L R X Y
  else 0

def actualTypeIShortRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short : ℕ) (T V : Finset ℕ) (β : ℕ → ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ :=
  ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
    ∑ r ∈ T, actualTypeILabelRow A e N hN f short aux r V β σ block j box L R X Y

def actualTypeIRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ :=
  actualTypeIShortRow A e N hN f 1 T V β σ block j box L R X Y

def actualTypeIFactoredRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ :=
  ∑ short ∈ S, g short * actualTypeIShortRow A e N hN f short T V β σ block j box L R X Y

def actualTypeIPairCarrierRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (V : Finset ℕ) (β : ℕ → ℂ)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ :=
  ∑ p ∈ P, actualTypeILabelRow A e N hN f 1 p.2 p.1 V β σ block j box L R X Y

def actualTypeIPairCarrierShortRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short : ℕ) (P : Finset (ℕ × ℕ)) (T V : Finset ℕ)
    (β : ℕ → ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ := by
  classical
  exact ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
    ∑ r ∈ T, if (r * short, aux) ∈ P then
      actualTypeILabelRow A e N hN f short aux r V β σ block j box L R X Y else 0

def actualTypeIPairCarrierFactoredRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (S T V : Finset ℕ) (β : ℕ → ℂ)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ :=
  ∑ short ∈ S, g short * actualTypeIPairCarrierShortRow
    A e N hN f short P T V β σ block j box L R X Y

theorem actualUnitRootHBBox_eq_row {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (q aux : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (hzero : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) 1 = 0) :
    Dispersion.actualUnitRootHBBox A e N hN f q aux σ block j box X Y =
      actualTypeILabelRow A e N hN f 1 aux q (Icc 1 Y)
        (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
        σ block j box 1 Y (hbWindowLower X block) (hbWindowUpper Y block) := by
  classical
  unfold Dispersion.actualUnitRootHBBox actualTypeILabelRow
  split_ifs with h
  · letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (modulus A * aux * q)) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero)
        (by simpa only [mul_one] using h.2.2.2.1)).ne'⟩
    simpa only [mul_one] using hbUnitCenteredRootBox_eq_row
      (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux q h.2.1)
      (A.primeSlopes (e (.inl 0)) * (modulus A * aux * q))
      (fun a => canonicalPrimeResidue A preCutoff e aux q a h.2.1
        (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1)) σ block j box X Y hzero
  · rfl

theorem actualTypeILabelRow_active_short {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) :
    actualTypeILabelRow A e N hN f short aux r V β σ block j box L R X Y =
      actualTypeILabelRow A e N hN f short aux r
        (activeTypeIShorts V (hbBoxLeft (dyadicHBCutoff block) j box
          (hbBoxOuterSelection σ block j box)) L R X Y) β σ block j box L R X Y := by
  classical
  unfold actualTypeILabelRow
  split_ifs with h
  · letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (modulus A * aux * (r * short))) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact hbTypeIRootRow_active_short _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rfl

theorem actualTypeIRow_active_short {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) :
    actualTypeIRow A e N hN f T V β σ block j box L R X Y =
      actualTypeIRow A e N hN f T
        (activeTypeIShorts V (hbBoxLeft (dyadicHBCutoff block) j box
          (hbBoxOuterSelection σ block j box)) L R X Y) β σ block j box L R X Y := by
  unfold actualTypeIRow actualTypeIShortRow
  apply sum_congr rfl
  intro aux haux
  exact sum_congr rfl (fun r hr => actualTypeILabelRow_active_short
    A e N hN f 1 aux r V β σ block j box L R X Y)

end
end Erdos287.ClassicalDI.TypeI
