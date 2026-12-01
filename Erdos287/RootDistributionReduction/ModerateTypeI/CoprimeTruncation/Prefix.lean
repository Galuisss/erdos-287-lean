import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.CenteredTail
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.MoebiusIdentity

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem finite_commonMoebius_exchange (C T S : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ d ∈ C, (ArithmeticFunction.moebius d : ℂ) *
      ∑ r ∈ T, ∑ s ∈ S, if d ∣ r ∧ d ∣ s then F r s else 0) =
      ∑ r ∈ T, ∑ s ∈ S,
        (∑ d ∈ C, if d ∣ r ∧ d ∣ s then (ArithmeticFunction.moebius d : ℂ) else 0) * F r s := by
  classical
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_mul]
  apply sum_congr rfl
  intro d hd
  split_ifs <;> ring

attribute [local irreducible] sieveDimension M26

def unitWFCoprimePoint {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S m : ℕ) : ℂ :=
  ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, (if r.Coprime s then (1 : ℂ) else 0) *
    (squarefreeArithmeticFactor g s *
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        if (r * s, aux) ∈ P then actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) m else 0)

def unitWFCoprimePrefixPoint {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter (fun d ↦ d ≤ K), (ArithmeticFunction.moebius d : ℂ) *
    ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        if (r * s, aux) ∈ P then actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) m else 0 else 0

theorem unitWFCoprimePoint_sub_prefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) (hTS : T * S ≤ D ^ 2) :
    unitWFCoprimePoint A e N hN f g P T S m - unitWFCoprimePrefixPoint A e N hN f g P T S K D m =
      unitWFCoprimeTailPoint A e N hN f g P T S K D m := by
  classical
  unfold unitWFCoprimePoint unitWFCoprimePrefixPoint unitWFCoprimeTailPoint
  rw [finite_commonMoebius_exchange, finite_commonMoebius_exchange, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro s hs
  rw [← sub_mul]
  change ((if r.Coprime s then (1 : ℂ) else 0) - commonMoebiusPrefix K D r s) * _ = _
  rw [commonMoebiusPrefix_error r s K D (mem_Icc.mp hr).1 (mem_Icc.mp hs).1
    ((Nat.mul_le_mul (mem_Icc.mp hr).2 (mem_Icc.mp hs).2).trans hTS)]

theorem actual_HB_WF_coprime_prefix_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (T S : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (Y D R : ℕ) (hTD : T * S ≤ D ^ 2)
    (hYR : Y ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 10 * N) (hDD : (D : ℝ) ≤ N ^ (3 / 5 : ℝ))
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length (A.primeForm (e (.inl 0)) R))
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∑ m ∈ Icc 1 Y, hbProductAbsoluteWeight U j box selection m *
      ‖unitWFCoprimePoint A e N hN f g P T S m -
        unitWFCoprimePrefixPoint A e N hN f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D m‖) ≤
        N ^ (1 - typeISmoothingExponent / 4) := by
  simp only [unitWFCoprimePoint_sub_prefix A e N hN f g P T S _ D _ hTD]
  exact actual_HB_WF_coprime_centered_tail_M26 A e hD hN f g hf hg P T S hT hS hTS Y D R hYR hRN hDD
    U j hj hj4 box hbox selection

end

end Erdos287.PairPrimeMoment
