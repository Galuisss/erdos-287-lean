import Erdos287.ClassicalDI.SharedShort.Deletion.EdgeLabelEnumeration
import Erdos287.ClassicalDI.SharedShort.Deletion.EdgeQuotientEnumeration
import Erdos287.ClassicalDI.SharedShort.Deletion.FixedArithmetic
import Erdos287.RootDistributionReduction.TypeIISharedShort.Edges.Support

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem typeIIShared_quotient_label_bound {ι : Type*} (R : Generic.Region ι)
    {z : Generic.Index} (hz : z ∈ R.domain) (col : Bool) :
    (R.labelValue z (col, true) : ℝ) ≤ R.x ^ (3 : ℕ) := by
  have hc := R.column_mem hz col
  simpa only [Generic.Region.labelValue, Generic.Region.factorValue, ite_true] using
    R.values col z.1 z.2.1 hc.1 hc.2.1 (z.column col) hc.2.2 (Sum.inl (1 : Fin 2))
      (by simp [dispersionFactorSet])



theorem typeIIShared_actual_rr_gcd_overlap_mem {n : ℕ} {ι : Type*}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ) (R : Generic.Region ι)
    (hroot : R.root = templateRootDifference A (e (.inl 0)) (e (.inl 1)))
    {z : Generic.Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hd : d ∈ squarefreeLabelTuples (R.labelValue z))
    (hc : sieveTypeIILabelCoefficient A e N hN f z d ≠ 0) {Y : ℝ}
    (hbad : Y < (Nat.gcd (d (false, true)) (d (true, true)) : ℝ)) :
    Nat.gcd (d (false, true)) (d (true, true)) ∈ R.overlapDivisors Y := by
  let q := Nat.gcd (d (false, true)) (d (true, true))
  have hsf : Squarefree q :=
    (squarefree_labels_divisor _ d hd (false, true)).2.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have hdiv : q ∣ R.labelValue z (false, true) :=
    (Nat.gcd_dvd_left _ _).trans (squarefree_labels_divisor _ d hd _).1
  have hq : (q : ℝ) ≤ R.x ^ (3 : ℕ) :=
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (R.labelValue_ne_zero hz _)) hdiv :
      (q : ℝ) ≤ R.labelValue z (false, true)).trans (typeIIShared_quotient_label_bound R hz false)
  have hcop : q.Coprime (preSieveModulus SieveModel.preCutoff A.modulus) :=
    ((scaledRootPairLabelCoefficient_coprime A SieveModel.preCutoff e
      (SieveModel.markedCoefficients e N hN) f R hz d hc).1 (false, true)).of_dvd_left
        (show q ∣ d (false, true) from Nat.gcd_dvd_left _ _)
  have hij : e (.inl 0) ≠ e (.inl 1) := by
    intro heq
    have hh : (0 : Fin 2) = 1 := Sum.inl.inj (e.injective heq)
    have hv := congrArg Fin.val hh
    norm_num at hv
  have hr : q.Coprime R.root.natAbs := by
    rw [hroot]
    exact (templateRootDifference_coprime_preSieve A SieveModel.preCutoff _ _ hij hcop).symm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsf.ne_zero, Nat.le_floor hq⟩, hbad, hr⟩

theorem typeIIShared_actual_qr_gcd_overlap_mem {n : ℕ} {ι : Type*}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ) (R : Generic.Region ι)
    {z : Generic.Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hd : d ∈ squarefreeLabelTuples (R.labelValue z))
    (hc : sieveTypeIILabelCoefficient A e N hN f z d ≠ 0)
    (hbad : Real.exp ((Real.log N) ^ (1 / 16 : ℝ)) <
      (Nat.gcd (d (false, false)) (d (true, true)) : ℝ)) :
    Nat.gcd (d (false, false)) (d (true, true)) ∈
      affineOverlapDivisors (preSieveModulus SieveModel.preCutoff A.modulus) N := by
  exact actual_affine_overlap_mem A e hN f R hz d hc false
    ((squarefree_labels_divisor _ d hd (false, false)).2.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
    (Nat.gcd_dvd_left _ _) hbad

theorem typeIIShared_actual_rq_gcd_overlap_mem {n : ℕ} {ι : Type*}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ) (R : Generic.Region ι)
    {z : Generic.Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hd : d ∈ squarefreeLabelTuples (R.labelValue z))
    (hc : sieveTypeIILabelCoefficient A e N hN f z d ≠ 0)
    (hbad : Real.exp ((Real.log N) ^ (1 / 16 : ℝ)) <
      (Nat.gcd (d (false, true)) (d (true, false)) : ℝ)) :
    Nat.gcd (d (false, true)) (d (true, false)) ∈
      affineOverlapDivisors (preSieveModulus SieveModel.preCutoff A.modulus) N := by
  exact actual_affine_overlap_mem A e hN f R hz d hc true
    ((squarefree_labels_divisor _ d hd (true, false)).2.squarefree_of_dvd (Nat.gcd_dvd_right _ _))
    (Nat.gcd_dvd_right _ _) hbad


end
end Erdos287.ClassicalDI.SharedShort.Deletion
