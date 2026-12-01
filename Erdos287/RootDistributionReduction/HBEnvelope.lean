import Erdos287.RootDistributionReduction.HBProductBoxes

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem arithmetic_prod_uniform_bound {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℝ)
    {C : ℝ} (hC : 1 ≤ C) (hf : ∀ i ∈ S, ∀ n, |f i n| ≤ C) :
    ∀ n, |(∏ i ∈ S, f i) n| ≤ C ^ S.card * (n.divisors.card : ℝ) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro n
    simp only [prod_empty, card_empty, pow_zero, mul_one, ArithmeticFunction.one_apply]
    split_ifs <;> norm_num
  | insert i S hi ih =>
    intro n
    by_cases hn0 : n = 0
    · simp only [hn0, ArithmeticFunction.map_zero, abs_zero]
      positivity
    rw [prod_insert hi, ArithmeticFunction.mul_apply, card_insert_of_notMem hi]
    calc
      _ ≤ ∑ p ∈ n.divisorsAntidiagonal, |f i p.1| * |(∏ a ∈ S, f a) p.2| := by
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun p ↦ f i p.1 * (∏ a ∈ S, f a) p.2) n.divisorsAntidiagonal
      _ ≤ ∑ p ∈ n.divisorsAntidiagonal, C ^ (S.card + 1) * (n.divisors.card : ℝ) ^ S.card := by
        apply sum_le_sum
        intro p hp
        have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hdiv : p.2 ∣ n := ⟨p.1, by rw [mul_comm]; exact hprod.symm⟩
        have hcard : (p.2.divisors.card : ℝ) ≤ n.divisors.card := by
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn0 hdiv)
        have hrest := (ih (fun a ha ↦ hf a (mem_insert_of_mem ha)) p.2).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard S.card) (pow_nonneg (by linarith) _))
        have hh := mul_le_mul (hf i (mem_insert_self _ _) p.1) hrest (abs_nonneg _) (by linarith : 0 ≤ C)
        simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors (n := n), card_map]
        rw [pow_succ]
        ring

theorem hb_factor_abs_bound (U j : ℕ) {f : ArithmeticFunction ℝ}
    (hf : f ∈ HeathBrown.factors U j) (n : ℕ) : |f n| ≤ 1 + Real.log n := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  simp only [HeathBrown.factors, List.mem_append, List.mem_singleton] at hf
  rcases hf with (hμ | hζ) | hlogf
  · rw [List.eq_of_mem_replicate hμ]
    have hh : |HeathBrown.moebiusTrunc U n| ≤ 1 := by
      rw [HeathBrown.moebiusTrunc_apply]
      split_ifs
      · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      · norm_num
    linarith only [hh, hlog]
  · rw [List.eq_of_mem_replicate hζ]
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
    split_ifs <;> simp only [Nat.cast_zero, Nat.cast_one, abs_zero, abs_one] <;> linarith only [hlog]
  · rw [hlogf, ArithmeticFunction.log_apply, abs_of_nonneg hlog]
    linarith

theorem hb_dyadic_factor_uniform_bound (U j B : ℕ) (hB : 0 < B)
    {boxIndex : ℕ} (hbox : boxIndex ∈ range (Nat.log 2 B + 1))
    (i : Fin (HeathBrown.factors U j).length) (n : ℕ) :
    |dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] boxIndex n| ≤ 1 + Real.log (2 * (B : ℝ)) := by
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hlogB : 0 ≤ Real.log (2 * (B : ℝ)) := Real.log_nonneg (by have := (show (1 : ℝ) ≤ B by exact_mod_cast hB); linarith)
  by_cases hn : dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] boxIndex n = 0
  · rw [hn, abs_zero]
    linarith only [hlogB]
  have hnbox := dyadicArithmeticFactor_nezero_bounds _ boxIndex n hn
  have hloB : 2 ^ boxIndex ≤ B :=
    (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hbox))).trans (Nat.pow_log_le_self 2 hB.ne')
  have hnB : n ≤ 2 * B := by
    have hh := hnbox.2.le
    rw [pow_succ] at hh
    nlinarith only [hh, hloB]
  have hn0 : 0 < n := (Nat.two_pow_pos boxIndex).trans_le hnbox.1
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlogn := Real.log_le_log hnreal (by exact_mod_cast hnB : (n : ℝ) ≤ 2 * (B : ℝ))
  have hf := hb_factor_abs_bound U j (List.getElem_mem i.isLt) n
  change |if n ∈ Ico (2 ^ boxIndex) (2 ^ (boxIndex + 1)) then (HeathBrown.factors U j)[i.val] n else 0| ≤ _
  rw [ite_eq_left (mem_Ico.mpr hnbox)]
  exact hf.trans (by linarith only [hlogn])

theorem hb_box_convolution_abs_bound (U j B : ℕ) (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (t : Finset (Fin (HeathBrown.factors U j).length)) (u : ℕ) :
    |(∏ i ∈ t, dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] (box i)) u| ≤
      (1 + Real.log (2 * (B : ℝ))) ^ 8 * (u.divisors.card : ℝ) ^ 8 := by
  have hC : 1 ≤ 1 + Real.log (2 * (B : ℝ)) := by
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hh := Real.log_nonneg (show 1 ≤ 2 * (B : ℝ) by linarith)
    linarith
  have hbound := arithmetic_prod_uniform_bound t
    (fun i ↦ dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] (box i)) hC
    (fun i hi n ↦ hb_dyadic_factor_uniform_bound U j B hB ((Fintype.mem_piFinset.mp hbox) i) i n) u
  by_cases hu0 : u = 0
  · simpa only [hu0, ArithmeticFunction.map_zero, abs_zero] using (show (0 : ℝ) ≤
      (1 + Real.log (2 * (B : ℝ))) ^ 8 * ((0 : ℕ).divisors.card : ℝ) ^ 8 by positivity)
  have hτ : (1 : ℝ) ≤ u.divisors.card := by exact_mod_cast one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  have ht8 : t.card ≤ 8 := by
    apply (card_le_univ t).trans
    rw [Fintype.card_fin, HeathBrown.factors_length U hj]
    omega
  exact hbound.trans (mul_le_mul (pow_le_pow_right₀ hC ht8) (pow_le_pow_right₀ hτ ht8) (by positivity) (by positivity))

theorem abs_dyadicArithmeticFactor_le (f : ArithmeticFunction ℝ) (b n : ℕ) :
    |dyadicArithmeticFactor f b n| ≤ |f n| := by
  classical
  change |if n ∈ Ico (2 ^ b) (2 ^ (b + 1)) then f n else 0| ≤ _
  split_ifs
  · exact le_rfl
  · simpa only [abs_zero] using abs_nonneg (f n)

/-- Both independent HB convolutions, after the second dyadic cutting, fit
the literal divisor-control envelope with an explicit logarithmic factor. -/
theorem hb_product_box_coefficient_norm (U j B : ℕ) (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (t : Finset (Fin (HeathBrown.factors U j).length)) (c d u v : ℕ) :
    ‖(dyadicArithmeticFactor (hbBoxLeft U j box t) c u : ℂ) *
      (dyadicArithmeticFactor (hbBoxRight U j box t) d v : ℂ)‖ ≤
        (1 + Real.log (2 * (B : ℝ))) ^ 16 * (u.divisors.card : ℝ) ^ 8 * (v.divisors.card : ℝ) ^ 8 := by
  have hleft := (abs_dyadicArithmeticFactor_le (hbBoxLeft U j box t) c u).trans
    (hb_box_convolution_abs_bound U j B hB hj hj4 box hbox t u)
  have hright := (abs_dyadicArithmeticFactor_le (hbBoxRight U j box t) d v).trans
    (hb_box_convolution_abs_bound U j B hB hj hj4 box hbox tᶜ v)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ ((1 + Real.log (2 * (B : ℝ))) ^ 8 * (u.divisors.card : ℝ) ^ 8) *
        ((1 + Real.log (2 * (B : ℝ))) ^ 8 * (v.divisors.card : ℝ) ^ 8) :=
      mul_le_mul hleft hright (abs_nonneg _) (by positivity)
    _ = _ := by rw [show 16 = 8 + 8 by omega, pow_add]; ring

end

end Erdos287.PairPrimeMoment
