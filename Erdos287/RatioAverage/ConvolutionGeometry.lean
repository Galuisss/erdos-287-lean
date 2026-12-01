import Erdos287.RatioAverage.Convolution

/-! Counting the complementary factors and selecting the longest dyadic length. -/

namespace Erdos287.RatioAverage

open scoped Classical

noncomputable def dyadicTailBox {k : ℕ} (L U : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun i => Finset.Icc (L i) (U i))

theorem dyadicTailBox_card {k : ℕ} (hk : k ≤ 7) (L U : Fin k → ℕ)
    (t : Fin k → ℝ) {T V : ℝ} (hT : 0 < T) (_hV : 0 ≤ V)
    (ht : ∀ i, 1 ≤ t i) (hL : ∀ i, t i ≤ L i) (hU : ∀ i, (U i : ℝ) ≤ 2 * t i)
    (hproduct : T * ∏ i, t i ≤ 2 * V) :
    ((dyadicTailBox L U).card : ℝ) ≤ 256 * V / T := by
  have hcard (i : Fin k) : ((Finset.Icc (L i) (U i)).card : ℝ) ≤ 2 * t i := by
    have hLi : 1 ≤ L i := by exact_mod_cast (ht i).trans (hL i)
    have hh : (Finset.Icc (L i) (U i)).card ≤ U i := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr hh).trans (hU i)
  have hprod : (∏ i, t i) ≤ 2 * V / T := by
    apply (le_div_iff₀ hT).mpr
    simpa only [mul_comm] using hproduct
  calc
    _ = ∏ i, ((Finset.Icc (L i) (U i)).card : ℝ) := by
      rw [dyadicTailBox, Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ i, 2 * t i := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hcard i)
    _ = (2 : ℝ) ^ k * ∏ i, t i := by rw [Finset.prod_mul_distrib]; simp
    _ ≤ 128 * (2 * V / T) := by
      apply mul_le_mul
      · exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk).trans_eq (by norm_num)
      · exact hprod
      · exact Finset.prod_nonneg fun i _ => (by linarith [ht i])
      · norm_num
    _ = _ := by ring

theorem dyadicTailBox_l1 {k : ℕ} (hk : k ≤ 7) (L U : Fin k → ℕ)
    (t : Fin k → ℝ) (g : Fin k → ℕ → ℂ) {T V C : ℝ}
    (hT : 0 < T) (hV : 0 ≤ V) (hC : 1 ≤ C)
    (ht : ∀ i, 1 ≤ t i) (hL : ∀ i, t i ≤ L i) (hU : ∀ i, (U i : ℝ) ≤ 2 * t i)
    (hproduct : T * ∏ i, t i ≤ 2 * V)
    (hg : ∀ i, ∀ n ∈ Finset.Icc (L i) (U i), ‖g i n‖ ≤ C) :
    (∑ x ∈ dyadicTailBox L U, ‖∏ i, g i (x i)‖) ≤ 256 * V / T * C ^ 7 := by
  calc
    _ ≤ ∑ _x ∈ dyadicTailBox L U, C ^ k := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_prod]
      calc
        _ ≤ ∏ _i : Fin k, C := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun i _ => hg i (x i) (Fintype.mem_piFinset.mp hx i))
        _ = _ := by simp
    _ = ((dyadicTailBox L U).card : ℝ) * C ^ k := by simp
    _ ≤ 256 * V / T * C ^ 7 := mul_le_mul
      (dyadicTailBox_card hk L U t hT hV ht hL hU hproduct)
      (pow_le_pow_right₀ hC hk) (by positivity) (by positivity)

theorem longest_length_power_bound {k : ℕ} (hk : k ≤ 7) {T V : ℝ}
    (hT : 1 ≤ T) (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) (hmax : ∀ i, t i ≤ T)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i) : V ≤ (2 * T) ^ 8 := by
  have hprod : (∏ i, t i) ≤ T ^ k := by
    calc
      _ ≤ ∏ _i : Fin k, T := Finset.prod_le_prod₀ (fun i _ => ht i) (fun i _ => hmax i)
      _ = _ := by simp
  calc
    V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i := hbox
    _ ≤ (2 : ℝ) ^ (k + 1) * T * T ^ k := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2 * T) ^ (k + 1) := by rw [mul_pow, pow_succ T k]; ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ 2 * T) (by omega)

theorem longest_length_log_lower {v V T : ℝ}
    (hv : 1000000000000000000000000 ≤ v) (hT : 0 < T)
    (hV : Real.exp (v / 15) ≤ V) (hbox : V ≤ (2 * T) ^ 8) : v / 128 ≤ Real.log T := by
  have hh := Real.log_le_log (Real.exp_pos (v / 15)) (hV.trans hbox)
  rw [Real.log_exp, Real.log_pow, Real.log_mul (by norm_num) hT.ne'] at hh
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num only [Nat.cast_ofNat] at hh
  linarith

end Erdos287.RatioAverage
