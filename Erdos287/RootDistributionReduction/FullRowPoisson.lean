import Erdos287.RootDistributionReduction.PoissonCarrierBudget
import Erdos287.RootDistributionReduction.HBLongUniform

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

theorem finite_pair_error_norm {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (F G : α → β → ℂ) (ε : ℝ)
    (h : ∀ a ∈ S, ∀ b ∈ T, ‖F a b - G a b‖ ≤ ε) :
    ‖(∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) * F a b) -
      (∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) * G a b)‖ ≤
      (∑ a ∈ S, ‖C a‖) * (∑ b ∈ T, ‖D b‖) * ε := by
  classical
  have heq : (∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) * F a b) -
      (∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) * G a b) =
      ∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) * (F a b - G a b) := by
    simp only [mul_sub, sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, ‖(C a * star (D b)) * (F a b - G a b)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun a ha ↦ norm_sum_le _ _))
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, ‖C a‖ * ‖D b‖ * ε := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (h a ha b hb) (by positivity)
    _ = _ := by simp only [sum_mul, mul_sum]; rw [sum_comm]

attribute [local irreducible] sieveDimension M26

def actualSmoothRowTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ v₁ ∈ V, ∑ v₂ ∈ V, (β v₁ * star (β v₂)) * actualSmoothedCRTTruncation A e N hN f T short v₁ v₂ M

theorem actual_smoothRow_all_labels_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (T V : Finset ℕ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ)) (hV : ∀ v ∈ V, 0 < v)
    (β : ℕ → ℂ) (short : ℕ) :
    ‖(smoothRowSquare M (fun u ↦ ∑ v ∈ V, β v * rootCRTColumn A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f T short u v) : ℂ) -
      actualSmoothRowTruncation A e N hN f T V β short M‖ ≤ (∑ v ∈ V, ‖β v‖) ^ 2 * N ^ (-82 : ℝ) := by
  have heq : (smoothRowSquare M (fun u ↦ ∑ v ∈ V, β v * rootCRTColumn A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f T short u v) : ℂ) =
      ∑ v₁ ∈ V, ∑ v₂ ∈ V, (β v₁ * star (β v₂)) *
        smoothedCRTColumnPair A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f T short v₁ v₂ M :=
    complex_smoothRowSquare M V β _
  rw [heq, actualSmoothRowTruncation, pow_two]
  exact finite_pair_error_norm V V β β _ _ _ (fun v₁ hv₁ v₂ hv₂ ↦
    actual_smoothedCRT_tail_budget_M26 A e hN hM hMN f hf T hT short v₁ v₂ (hV v₁ hv₁) (hV v₂ hv₂))

theorem actual_hb_smoothRow_tail_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N)
    (hBT : B ≤ A.primeForm (e (.inl 0)) T₀) (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (a short : ℕ)
    (hVN : (2 : ℝ) ^ (a + 1) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (T : Finset ℕ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ)) (q : ℕ) [NeZero q] (m : ZMod q) :
    let V := Ico (2 ^ a) (2 ^ (a + 1))
    let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) *
      ZMod.stdAddChar (m * (v : ZMod q))
    ‖(smoothRowSquare M (fun u ↦ ∑ v ∈ V, β v * rootCRTColumn A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f T short u v) : ℂ) -
      actualSmoothRowTruncation A e N hN f T V β short M‖ ≤ N ^ (-79 : ℝ) := by
  dsimp only
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let V := Ico (2 ^ a) (2 ^ (a + 1))
  let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) * ZMod.stdAddChar (m * (v : ZMod q))
  have hvpos (v : ℕ) (hv : v ∈ V) : 0 < v := (Nat.two_pow_pos a).trans_le (mem_Ico.mp hv).1
  have hvle (v : ℕ) (hv : v ∈ V) : (v : ℝ) ≤ N :=
    (show (v : ℝ) ≤ (2 : ℝ) ^ (a + 1) by exact_mod_cast (mem_Ico.mp hv).2.le).trans hVN
  have hnorm (v : ℕ) (hv : v ∈ V) : ‖β v‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
    rw [show β v = (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) * ZMod.stdAddChar (m * (v : ZMod q)) from rfl,
      norm_mul, Kloosterman.stdAddChar_norm, mul_one]
    exact hb_left_coefficient_uniform_M26 A hD hN _ hB hT₀N hBT U j hj hj4 box hbox selectionᶜ a v (hvpos v hv)
      ((hvle v hv).trans (le_self_pow₀ hN1 (by norm_num : (3 : ℕ) ≠ 0)))
  have hcard : (V.card : ℝ) ≤ N := positive_nat_finset_card_le V hN0.le (fun v hv ↦ ⟨hvpos v hv, hvle v hv⟩)
  have hmass : (∑ v ∈ V, ‖β v‖) ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18) := by
    calc
      _ ≤ ∑ _v ∈ V, N ^ (2 / (10 : ℝ) ^ 18) := sum_le_sum hnorm
      _ = (V.card : ℝ) * N ^ (2 / (10 : ℝ) ^ 18) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N * N ^ (2 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by nth_rw 1 [← Real.rpow_one N]; exact (Real.rpow_add hN0 _ _).symm
  apply (actual_smoothRow_all_labels_tail_M26 A e hN hM hMN f hf T V hT hvpos β short).trans
  calc
    _ ≤ (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ 2 * N ^ (-82 : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ norm_nonneg _)) hmass 2) (by positivity)
    _ = N ^ (-80 + 4 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

end

end Erdos287.PairPrimeMoment
