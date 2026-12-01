import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.Functionals
import Erdos287.RootDistributionReduction.UnitDensityNonneg
import Erdos287.RootDistributionReduction.UnitZeroProjection

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order
set_option linter.constructorNameAsVariable false

def actualDensityLabels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (S T : Finset ℕ) (short : ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact (S ×ˢ T).filter (fun p ↦ actualPoissonLabelGood A e N short p.1 p.2)

abbrev ActualDensityLabel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (S T : Finset ℕ) (short : ℕ) :=
  {p : ℕ × ℕ // p ∈ actualDensityLabels A e N S T short}

abbrev ActualDensityRoot {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (S T : Finset ℕ) (short : ℕ) :=
  Σ d : ActualDensityLabel A e N S T short, {a : ℕ // a ∈ retainedAuxiliaryRoots A e d.val.1}

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualDensityLabel_good (d : ActualDensityLabel A e N S T short) :
    actualPoissonLabelGood A e N short d.val.1 d.val.2 := by
  classical
  exact (mem_filter.mp d.property).2

def actualDensityModulus (i : ActualDensityRoot A e N S T short) : ℕ :=
  A.primeSlopes (e (.inl 0)) *
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * i.1.val.1 * (i.1.val.2 * short))

instance actualDensityModulus_neZero (i : ActualDensityRoot A e N S T short) :
    NeZero (actualDensityModulus i) := by
  have h := actualDensityLabel_good i.1
  exact ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩

def actualDensityResidue (i : ActualDensityRoot A e N S T short) : ℕ :=
  let h := actualDensityLabel_good i.1
  letI : NeZero (i.1.val.2 * short) := ⟨h.2.2.2.1.ne'⟩
  canonicalPrimeResidue A _ e i.1.val.1 (i.1.val.2 * short) i.2.val h.2.1 h.2.2.2.2.1

theorem actualDensityResidue_coprime (i : ActualDensityRoot A e N S T short) :
    (actualDensityResidue i).Coprime (actualDensityModulus i) := by
  have h := actualDensityLabel_good i.1
  letI : NeZero (i.1.val.2 * short) := ⟨h.2.2.2.1.ne'⟩
  exact canonicalPrimeResidue_coprime A _ e i.1.val.1 (i.1.val.2 * short) i.2.val
    h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 i.2.property

def actualDensityWeight (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N S T short) : ℂ :=
  retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f
    i.1.val.1 i.1.val.2 (actualDensityLabel_good i.1).2.1 i.2.val

end

end Erdos287.PairPrimeMoment
