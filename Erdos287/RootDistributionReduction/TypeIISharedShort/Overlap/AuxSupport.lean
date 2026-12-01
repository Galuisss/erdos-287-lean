import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.Enumeration
import Erdos287.RootDistributionReduction.TypeIIDeletions

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset TypeIIDeletions SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_actual_aux_gcd_overlap_mem {n : ℕ} {ι : Type*}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ) (R : Region ι)
    {z : Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hd : d ∈ squarefreeLabelTuples (R.labelValue z))
    (hc : sieveTypeIILabelCoefficient A e N hN f z d ≠ 0)
    (hbad : Real.exp ((Real.log N) ^ (1 / 16 : ℝ)) <
      (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)) :
    Nat.gcd (d (false, false)) (d (true, false)) ∈
      affineOverlapDivisors (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) N := by
  exact actual_affine_overlap_mem A e hN f R hz d hc false
    ((squarefree_labels_divisor _ d hd (false, false)).2.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
    (Nat.gcd_dvd_left _ _) hbad

end
end Erdos287.PairPrimeMoment
