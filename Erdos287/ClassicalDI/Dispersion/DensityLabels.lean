import Erdos287.ClassicalDI.Dispersion.RootWeights
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityData

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  SieveModel.preCutoff SieveModel.markedCoefficients

def poissonLabelGood {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (short aux r : ℕ) : Prop :=
  Squarefree aux ∧ aux.Coprime (modulus A) ∧ (aux : ℝ) ≤ N ^ (2 * δ) ∧
    0 < r * short ∧ (r * short).Coprime (modulus A * aux) ∧
    (A.primeSlopes (e (.inl 1))).Coprime (r * short)

def actualDensityLabels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (S T : Finset ℕ) (short : ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact (S ×ˢ T).filter (fun p => poissonLabelGood A e N short p.1 p.2)

abbrev ActualDensityLabel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (S T : Finset ℕ) (short : ℕ) :=
  {p : ℕ × ℕ // p ∈ actualDensityLabels A e N S T short}

abbrev ActualDensityRoot {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (S T : Finset ℕ) (short : ℕ) :=
  Σ d : ActualDensityLabel A e N S T short, {a : ℕ // a ∈ retainedAuxiliaryRoots A e d.val.1}

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualDensityLabel_good (d : ActualDensityLabel A e N S T short) :
    poissonLabelGood A e N short d.val.1 d.val.2 := by
  classical
  exact (mem_filter.mp d.property).2

def actualDensityModulus (i : ActualDensityRoot A e N S T short) : ℕ :=
  A.primeSlopes (e (.inl 0)) * (modulus A * i.1.val.1 * (i.1.val.2 * short))

instance actualDensityModulus_neZero (i : ActualDensityRoot A e N S T short) :
    NeZero (actualDensityModulus i) := by
  have h := actualDensityLabel_good i.1
  exact ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩

def actualDensityResidue (i : ActualDensityRoot A e N S T short) : ℕ :=
  let h := actualDensityLabel_good i.1
  letI : NeZero (i.1.val.2 * short) := ⟨h.2.2.2.1.ne'⟩
  canonicalPrimeResidue A preCutoff e i.1.val.1 (i.1.val.2 * short) i.2.val h.2.1 h.2.2.2.2.1

theorem actualDensityResidue_coprime (i : ActualDensityRoot A e N S T short) :
    (actualDensityResidue i).Coprime (actualDensityModulus i) := by
  have h := actualDensityLabel_good i.1
  letI : NeZero (i.1.val.2 * short) := ⟨h.2.2.2.1.ne'⟩
  exact canonicalPrimeResidue_coprime A preCutoff e i.1.val.1 (i.1.val.2 * short) i.2.val
    h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 i.2.property

def actualDensityWeight (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N S T short) : ℂ :=
  retainedRootWFWeight A preCutoff e
    (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
    f i.1.val.1 i.1.val.2 (actualDensityLabel_good i.1).2.1 i.2.val

end

end Erdos287.ClassicalDI.Dispersion
