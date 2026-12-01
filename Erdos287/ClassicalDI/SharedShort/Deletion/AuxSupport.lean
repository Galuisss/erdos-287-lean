import Erdos287.ClassicalDI.SharedShort.Deletion.FixedArithmetic
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.AuxSupport

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem typeIIShared_actual_aux_gcd_overlap_mem {n : ℕ} {ι : Type*}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ) (R : Generic.Region ι)
    {z : Generic.Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hd : d ∈ squarefreeLabelTuples (R.labelValue z))
    (hc : sieveTypeIILabelCoefficient A e N hN f z d ≠ 0)
    (hbad : Real.exp ((Real.log N) ^ (1 / 16 : ℝ)) <
      (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)) :
    Nat.gcd (d (false, false)) (d (true, false)) ∈
      affineOverlapDivisors (preSieveModulus SieveModel.preCutoff A.modulus) N := by
  exact actual_affine_overlap_mem A e hN f R hz d hc false
    ((squarefree_labels_divisor _ d hd (false, false)).2.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
    (Nat.gcd_dvd_left _ _) hbad


end
end Erdos287.ClassicalDI.SharedShort.Deletion
