import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ModelLinearity
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PrefixFrequency
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.Reindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

 theorem unitWFCoprimePrefixFrequency_eq_scaled_rows {n : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    unitWFCoprimePrefixFrequency e N hN g P T S K D V β F =
      ∑ d ∈ (Icc 1 D).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
        ∑ r ∈ Icc 1 (T / d), ∑ s ∈ Icc 1 (S / d), squarefreeArithmeticFactor g (d * s) *
          ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
            if ((d * r) * (d * s), aux) ∈ P then ∑ v ∈ V, β v * F (d * s) aux (d * r) v else 0 := by
  classical
  unfold unitWFCoprimePrefixFrequency
  apply sum_congr rfl
  intro d hd
  apply congrArg (fun z : ℂ ↦ (ArithmeticFunction.moebius d : ℂ) * z)
  exact sum_positive_common_multiples T S d (mem_Icc.mp (mem_filter.mp hd).1).1 _

 theorem actualUnitSplitLabelFourierModel_twist_divisibility {n q : ℕ} [NeZero q]
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (m : ZMod q)
    (d order : ℕ) (M τ H : ℝ) (s aux r v : ℕ) :
    actualUnitSplitLabelFourierModel A e N hN (additiveWFTwist (divisibleWFFactor f d) m) order M τ H s aux r v =
      if d ∣ r then actualUnitSplitLabelFourierModel A e N hN (additiveWFTwist f m) order M τ H s aux r v else 0 := by
  rw [actualUnitSplitLabelFourierModel_twist, actualUnitSplitLabelFourierModel_divisibility]
  by_cases hd : d ∣ r
  · rw [ite_eq_left hd, ite_eq_left hd, actualUnitSplitLabelFourierModel_twist]
  · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]

 theorem actualUnitSplitLabelFourierModel_divisible_twist_sum {n q : ℕ} [NeZero q]
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (m : ZMod q)
    (T d order : ℕ) (hd : 0 < d) (M τ H : ℝ) (s aux v : ℕ) :
    (∑ r ∈ Icc 1 T,
      actualUnitSplitLabelFourierModel A e N hN (additiveWFTwist (divisibleWFFactor f d) m) order M τ H s aux r v) =
      ∑ r ∈ Icc 1 (T / d),
        actualUnitSplitLabelFourierModel A e N hN (additiveWFTwist f m) order M τ H s aux (d * r) v := by
  simp_rw [actualUnitSplitLabelFourierModel_twist_divisibility]
  exact sum_positive_multiples T d hd _

end

end Erdos287.PairPrimeMoment
