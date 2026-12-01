import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.LabelProduct
import Erdos287.ClassicalDI.Dispersion.RootWeights
import Erdos287.RootDistributionReduction.TypeIICoefficients

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients Generic
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem region_column_pos {ι : Type*} (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain) (col : Bool) :
    0 < z.1 ∧ 0 < z.column col := by
  have hmem := R.column_mem hz col
  refine ⟨(mem_Icc.mp hmem.1).1, ?_⟩
  have hcol := (dispersionProgression_mem _ _ _ _ _ _).mp hmem.2.2
  exact (Nat.zero_le _).trans_lt (mem_Ioc.mp hcol.1).1

theorem scaledRootPairLabelCoefficient_norm {k n H J : ℕ} {ι : Type*}
    (A : IntegerTemplate k) (U : ℕ) (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hlam : ∀ d, |lam d| ≤ 1) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : 0 < H) (hHJ : H ≤ J) (hJ : 2 ≤ J) :
    ‖scaledRootPairLabelCoefficient A U e lam f z d‖ ≤
      ∏ role, ((d role).divisors.card : ℝ) ^ J := by
  classical
  rw [scaledRootPairLabelCoefficient]
  split_ifs with hdiv
  · have hu : 0 < z.1 / A.primeSlopes (e (.inl 1)) := by
      have heq := Nat.mul_div_cancel' hdiv
      by_contra hh
      have hzero := Nat.eq_zero_of_not_pos hh
      rw [hzero, mul_zero] at heq
      exact (region_column_pos R hz false).1.ne' heq.symm
    apply rootPairLabelCoefficient_norm A U e lam f _ _ _ _ d
    · exact Nat.mul_pos hu (region_column_pos R hz false).2
    · exact Nat.mul_pos hu (region_column_pos R hz true).2
    · exact hlam
    · exact hf
    · exact hH
    · exact hHJ
    · exact hJ
  · rw [norm_zero]
    exact prod_nonneg (fun _ _ ↦ by positivity)


def sieveTypeIILabelCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (z : Generic.Index) (d : LabelRole → ℕ) : ℂ :=
  scaledRootPairLabelCoefficient A SieveModel.preCutoff e (SieveModel.markedCoefficients e N hN) f z d

theorem sieveTypeIILabelCoefficient_norm {n : ℕ} {ι : Type*} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) :
    ‖sieveTypeIILabelCoefficient A e N hN f z d‖ ≤
      ∏ role, ((d role).divisors.card : ℝ) ^ typeIILabelExponent :=
  scaledRootPairLabelCoefficient_norm A _ e _ f R hz d (Dispersion.abs_markedCoefficients_le_one e N hN) hf
    (by norm_num) (by norm_num [typeIILabelExponent]) (by norm_num [typeIILabelExponent])


end
end Erdos287.ClassicalDI.SharedShort.Deletion
