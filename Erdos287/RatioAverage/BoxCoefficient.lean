import Erdos287.RatioAverage.RoughBox

/-! Actual divisor domination of the coefficients in a finite rough box. -/

namespace Erdos287.RatioAverage

open scoped Classical

theorem multiplicative_box_fiber_card {k : ℕ} (L U : Fin k → ℕ) (L0 U0 n : ℕ)
    (hL : ∀ i, 1 ≤ L i) (hn : 0 < n) :
    (((dyadicTailBox L U) ×ˢ Finset.Icc L0 U0).filter
      (fun x => x.2 * ∏ i, x.1 i = n)).card ≤ n.divisors.card ^ k := by
  classical
  calc
    _ ≤ (Fintype.piFinset (fun _ : Fin k => n.divisors)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x.1)
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        apply Fintype.mem_piFinset.mpr
        intro i
        apply Nat.mem_divisors.mpr
        refine ⟨?_, hn.ne'⟩
        have hdiv : x.1 i ∣ ∏ j, x.1 j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        exact hdiv.trans (hx'.2 ▸ Nat.dvd_mul_left (∏ j, x.1 j) x.2)
      · intro x hx y hy hxy
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hybox := (Finset.mem_product.mp hy'.1).1
        have hprod : 0 < ∏ i, y.1 i := Finset.prod_pos fun i _ => by
          have hh := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hybox i)).1
          exact lt_of_lt_of_le (by have := hL i; omega) hh
        dsimp only at hxy
        apply Prod.ext hxy
        apply Nat.eq_of_mul_eq_mul_right hprod
        simpa only [hxy] using hx'.2.trans hy'.2.symm
    _ = _ := by rw [Fintype.card_piFinset]; simp

theorem RoughBox.norm_coefficient_le {k : ℕ} (B : RoughBox k) (hk : k ≤ 7)
    {v w : ℝ} (hv : 0 ≤ v) (hL0 : 1 ≤ B.frontLower) (hL : ∀ i, 1 ≤ B.tailLower i)
    (hU0 : Real.log B.frontUpper ≤ v) (hU : ∀ i, Real.log (B.tailUpper i) ≤ v)
    (A Z n : ℕ) (hn : 0 < n) :
    ‖B.coefficient w A Z n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
  classical
  have hC : 1 ≤ 2 + v := by linarith
  have hτ : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast (Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩)
  have hfront (m : ℕ) (hm : m ∈ Finset.Icc B.frontLower B.frontUpper) :
      ‖roughFactor B.frontKind w m‖ ≤ 2 + v := by
    have hmpos : (0 : ℝ) < m := by have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show 0 < m by omega)
    apply norm_roughFactor_le hv
    exact (Real.log_le_log hmpos (by exact_mod_cast (Finset.mem_Icc.mp hm).2)).trans hU0
  have htail (i : Fin k) (m : ℕ) (hm : m ∈ Finset.Icc (B.tailLower i) (B.tailUpper i)) :
      ‖roughFactor (B.tailKind i) w m‖ ≤ 2 + v := by
    have hmpos : (0 : ℝ) < m := by
      have := (Finset.mem_Icc.mp hm).1
      have := hL i
      exact_mod_cast (show 0 < m by omega)
    apply norm_roughFactor_le hv
    exact (Real.log_le_log hmpos (by exact_mod_cast (Finset.mem_Icc.mp hm).2)).trans (hU i)
  unfold RoughBox.coefficient intervalConvolution
  split_ifs
  · let S := ((dyadicTailBox B.tailLower B.tailUpper) ×ˢ Finset.Icc B.frontLower B.frontUpper).filter
      (fun x => x.2 * ∏ i, x.1 i = n)
    have heq : finiteConvolution
        (dyadicTailBox B.tailLower B.tailUpper ×ˢ Finset.Icc B.frontLower B.frontUpper)
        (fun x => x.2 * ∏ i, x.1 i)
        (fun x => roughFactor B.frontKind w x.2 * ∏ i, roughFactor (B.tailKind i) w (x.1 i)) n =
        ∑ x ∈ S, roughFactor B.frontKind w x.2 * ∏ i, roughFactor (B.tailKind i) w (x.1 i) := by
      rw [finiteConvolution, Finset.sum_filter]
    rw [heq]
    calc
      _ ≤ ∑ x ∈ S, ‖roughFactor B.frontKind w x.2 * ∏ i, roughFactor (B.tailKind i) w (x.1 i)‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ S, (2 + v) ^ (k + 1) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
        rw [norm_mul, norm_prod]
        calc
          _ ≤ (2 + v) * ∏ _i : Fin k, (2 + v) := mul_le_mul (hfront _ hx'.2)
            (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun i _ => htail i _ (Fintype.mem_piFinset.mp hx'.1 i))) (by positivity) (by linarith)
          _ = _ := by simp [pow_succ, mul_comm]
      _ = (S.card : ℝ) * (2 + v) ^ (k + 1) := by simp
      _ ≤ (n.divisors.card : ℝ) ^ k * (2 + v) ^ (k + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast multiplicative_box_fiber_card B.tailLower B.tailUpper B.frontLower B.frontUpper n hL hn
      _ ≤ (n.divisors.card : ℝ) ^ 8 * (2 + v) ^ 8 := mul_le_mul
        (pow_le_pow_right₀ hτ (by omega)) (pow_le_pow_right₀ hC (by omega)) (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  · rw [norm_zero]
    positivity

end Erdos287.RatioAverage
