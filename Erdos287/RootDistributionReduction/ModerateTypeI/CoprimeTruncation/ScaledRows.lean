import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.SourcePrefix

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem unitWFCoprimePrefixPoint_eq_scaled_rows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) :
    unitWFCoprimePrefixPoint A e N hN f g P T S K D m =
      ∑ d ∈ (Icc 1 D).filter (fun d ↦ d ≤ K), (ArithmeticFunction.moebius d : ℂ) *
        ∑ r ∈ Icc 1 (T / d), ∑ s ∈ Icc 1 (S / d), squarefreeArithmeticFactor g (d * s) *
          ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
            if ((d * r) * (d * s), aux) ∈ P then
              actualUnitLabelShortRow A e N hN f (d * s) aux (d * r) {1} (fun _ ↦ 1) m else 0 := by
  classical
  unfold unitWFCoprimePrefixPoint
  apply sum_congr rfl
  intro d hd
  apply congrArg (fun z : ℂ ↦ (ArithmeticFunction.moebius d : ℂ) * z)
  exact sum_positive_common_multiples T S d (mem_Icc.mp (mem_filter.mp hd).1).1 _

theorem scaledWF_prime_modulus (a W aux d r s : ℕ) :
    a * (W * aux * ((d * r) * (d * s))) = (a * W * aux) * (d ^ 2 * r * s) := by ring

end

end Erdos287.PairPrimeMoment
