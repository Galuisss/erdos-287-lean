import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.PowerBudget
import Erdos287.RootDistributionReduction.HBLongUniform
import Erdos287.RootDistributionReduction.TypeIPlainRowBound

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

def hbProductAbsoluteWeight (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (m : ℕ) : ℝ :=
  ∑ p ∈ m.divisorsAntidiagonal,
    ‖(hbBoxLeft U j box selection p.1 : ℂ)‖ * ‖(hbBoxRight U j box selection p.2 : ℂ)‖

theorem divisorsAntidiagonal_card_le_divisors (m : ℕ) :
    m.divisorsAntidiagonal.card ≤ m.divisors.card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    have hh := Nat.mem_divisorsAntidiagonal.mp hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hh.1.symm⟩, hh.2⟩
  · intro p hp q hq he
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp))
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1, he, (Nat.mem_divisorsAntidiagonal.mp hq).1]

attribute [local irreducible] sieveDimension M26

theorem hbProductAbsoluteWeight_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (i : Fin sieveDimension) {B T : ℕ} (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T)
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (m : ℕ) (hm : 0 < m) (hmN : (m : ℝ) ≤ N ^ (3 : ℕ)) :
    hbProductAbsoluteWeight U j box selection m ≤ N ^ (5 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hτ : (m.divisors.card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    simpa only [pow_one] using divisor_pow_le_tiny_rpow_M26 hN hm hmN
      (show 1 ≤ sieveDimension from sieveDimension_pos)
  have hp (p : ℕ × ℕ) (hp : p ∈ m.divisorsAntidiagonal) :
      ‖(hbBoxLeft U j box selection p.1 : ℂ)‖ * ‖(hbBoxRight U j box selection p.2 : ℂ)‖ ≤
        N ^ (4 / (10 : ℝ) ^ 18) := by
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp1 : 0 < p.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hp2 : 0 < p.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hp1N : (p.1 : ℝ) ≤ N ^ (3 : ℕ) :=
      (show (p.1 : ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd hm ⟨p.2, hprod.symm⟩).trans hmN
    have hp2N : (p.2 : ℝ) ≤ N ^ (3 : ℕ) :=
      (show (p.2 : ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd hm ⟨p.1, by rw [mul_comm, hprod]⟩).trans hmN
    have hleft := hb_left_coefficient_uniform_M26 A hD hN i hB hTN hBT U j hj hj4 box hbox selection (Nat.log 2 p.1) p.1 hp1 hp1N
    have hi : p.1 ∈ Ico (2 ^ Nat.log 2 p.1) (2 ^ (Nat.log 2 p.1 + 1)) :=
      mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hp1.ne', Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _⟩
    have he : dyadicArithmeticFactor (hbBoxLeft U j box selection) (Nat.log 2 p.1) p.1 =
        hbBoxLeft U j box selection p.1 := ite_eq_left hi
    rw [he] at hleft
    calc
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) :=
        mul_le_mul hleft (hb_right_plain_uniform_M26 A hD hN i hB hTN hBT U j hj hj4 box hbox selection p.2 hp2 hp2N)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  calc
    _ ≤ ∑ _p ∈ m.divisorsAntidiagonal, N ^ (4 / (10 : ℝ) ^ 18) := sum_le_sum hp
    _ = (m.divisorsAntidiagonal.card : ℝ) * N ^ (4 / (10 : ℝ) ^ 18) := by simp
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right ((show (m.divisorsAntidiagonal.card : ℝ) ≤ m.divisors.card by
        exact_mod_cast divisorsAntidiagonal_card_le_divisors m).trans hτ) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem actual_HB_WF_commonDivisorCount_tail_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H) (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ H)
    (hH : 2 * H + 3 ≤ sieveDimension) (T S : Finset ℕ) (Y D R : ℕ)
    (hYR : Y ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 10 * N)
    (hDD : (D : ℝ) ≤ N ^ (3 / 5 : ℝ))
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length (A.primeForm (e (.inl 0)) R))
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∑ m ∈ Icc 1 Y, hbProductAbsoluteWeight U j box selection m *
      wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f g
        (Ioc ⌊N ^ typeISmoothingExponent⌋₊ D) T S m) ≤ N ^ (1 - typeISmoothingExponent / 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hY := (show (Y : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast hYR).trans
    (primeForm_endpoint_bounds_M26 A hD hN _ hRN)
  have hK : 0 < ⌊N ^ typeISmoothingExponent⌋₊ := by
    have hx : (1 : ℝ) ≤ N ^ typeISmoothingExponent :=
      Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
    apply Nat.lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ))
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have hB : 0 < A.primeForm (e (.inl 0)) R := (Nat.zero_le _).trans_lt (primeForm_gt_variable A _ _)
  calc
    _ ≤ ∑ m ∈ Icc 1 Y, N ^ (5 / (10 : ℝ) ^ 18) *
        wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f g
          (Ioc ⌊N ^ typeISmoothingExponent⌋₊ D) T S m := by
      apply sum_le_sum
      intro m hm
      apply mul_le_mul_of_nonneg_right
      · apply hbProductAbsoluteWeight_M26 A hD hN (e (.inl 0)) hB hRN le_rfl U j hj hj4 box hbox selection m (mem_Icc.mp hm).1
        exact ((show (m : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hm).2).trans hY).trans
          (by rw [← Real.rpow_natCast N 3]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      · unfold wfCommonDivisorPointMass
        positivity
    _ ≤ N ^ (5 / (10 : ℝ) ^ 18) * (N ^ (3 / (10 : ℝ) ^ 18) * ((Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊ + D)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (actual_wfCommonDivisorPointMass_sum_M26 A e hD hN f g hf hg hH T S Y _ D R hK hYR hRN) (by positivity)
    _ = N ^ (8 / (10 : ℝ) ^ 18) * ((Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊ + D) := by
      rw [← mul_assoc, ← Real.rpow_add hN0]; congr 1; ring
    _ ≤ N ^ (100 / (10 : ℝ) ^ 18) * ((Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊ + D) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by positivity)
    _ ≤ _ := typeISquareDivisorTail_power_budget_M26 hN hY hDD

end

end Erdos287.PairPrimeMoment
