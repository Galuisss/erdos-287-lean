import Erdos287.FactorableUpper.PrimeBoxes
import Erdos287.Selberg.SupportScale

/-! Convolving the small-prime square into the larger factor preserves the sieve level. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset

theorem norm_divisorPower_mono (f : ArithmeticFunction ℂ) {j k : ℕ} (hjk : j ≤ k)
    (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ j) (n : ℕ) :
    ‖f n‖ ≤ (n.divisors.card : ℝ) ^ k := by
  by_cases hn0 : n = 0
  · simp [hn0]
  have hτ : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
  exact (hf n).trans (pow_le_pow_right₀ hτ hjk)

theorem norm_convolution_divisorPower (f g : ArithmeticFunction ℂ) (j k : ℕ)
    (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ j)
    (hg : ∀ n, ‖g n‖ ≤ (n.divisors.card : ℝ) ^ k) (n : ℕ) :
    ‖(f * g) n‖ ≤ (n.divisors.card : ℝ) ^ (j + k + 1) := by
  by_cases hn0 : n = 0
  · simp [hn0]
  rw [ArithmeticFunction.mul_apply]
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖f p.1‖ * ‖g p.2‖ := by
      simpa only [norm_mul] using norm_sum_le n.divisorsAntidiagonal (fun p => f p.1 * g p.2)
    _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ) ^ (j + k) := by
      apply sum_le_sum
      intro p hp
      have hpn := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hd₁ : p.1 ∣ n := ⟨p.2, hpn.symm⟩
      have hd₂ : p.2 ∣ n := ⟨p.1, by simpa only [Nat.mul_comm] using hpn.symm⟩
      have hc₁ : (p.1.divisors.card : ℝ) ≤ n.divisors.card := by
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn0 hd₁)
      have hc₂ : (p.2.divisors.card : ℝ) ≤ n.divisors.card := by
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn0 hd₂)
      have hf' := (hf p.1).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hc₁ j)
      have hg' := (hg p.2).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hc₂ k)
      simpa only [pow_add] using mul_le_mul hf' hg' (norm_nonneg _) (by positivity)
    _ = (n.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ (j + k) := by
      rw [sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors (n := n), card_map]
    _ = _ := by rw [pow_succ]; ring

theorem convolution_support (f g : ArithmeticFunction ℂ) {X Y : ℝ} (hX : 0 ≤ X)
    (hf : ∀ n, f n ≠ 0 → (n : ℝ) ≤ X) (hg : ∀ n, g n ≠ 0 → (n : ℝ) ≤ Y)
    {n : ℕ} (hn : (f * g) n ≠ 0) : (n : ℝ) ≤ X * Y := by
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨p, hp, hp0⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hf0, hg0⟩ := mul_ne_zero_iff.mp hp0
  have hm := mul_le_mul (hf p.1 hf0) (hg p.2 hg0) (Nat.cast_nonneg _) hX
  have heq : (p.1 : ℝ) * p.2 = n := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
  simpa only [heq] using hm

private theorem convolve_ordered (w σ : ArithmeticFunction ℂ) {j a : ℕ} {D E X Y : ℝ}
    (hE : 1 ≤ E) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X * Y = D) (hEY : E ≤ Y)
    (hw : DivisorWellFactorable j (D / E) w)
    (hσsupp : ∀ n, σ n ≠ 0 → (n : ℝ) ≤ E)
    (hσnorm : ∀ n, ‖σ n‖ ≤ (n.divisors.card : ℝ) ^ a) :
    ∃ f g : ArithmeticFunction ℂ, w * σ = f * g ∧
      (∀ n, f n ≠ 0 → (n : ℝ) ≤ X) ∧ (∀ n, g n ≠ 0 → (n : ℝ) ≤ Y) ∧
      (∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (j + a + 1)) ∧
      (∀ n, ‖g n‖ ≤ (n.divisors.card : ℝ) ^ (j + a + 1)) := by
  have hE0 : 0 < E := lt_of_lt_of_le (by norm_num) hE
  have hYE : 1 ≤ Y / E := (le_div_iff₀ hE0).mpr (by simpa using hEY)
  have hprod : X * (Y / E) = D / E := by rw [← mul_div_assoc, hXY]
  obtain ⟨f, g, heq, hfs, hgs, hfn, hgn⟩ := hw X (Y / E) hX hYE hprod
  refine ⟨f, g * σ, by rw [heq, mul_assoc], hfs, ?_,
    norm_divisorPower_mono f (by omega) hfn, norm_convolution_divisorPower g σ j a hgn hσnorm⟩
  intro n hn
  have hs := convolution_support g σ (by positivity : 0 ≤ Y / E) hgs hσsupp hn
  rwa [div_mul_cancel₀ Y hE0.ne'] at hs

theorem convolve_wellFactorable (w σ : ArithmeticFunction ℂ) {j a : ℕ} {D E : ℝ}
    (hE : 1 ≤ E) (hDE : E ^ 2 ≤ D) (hw : DivisorWellFactorable j (D / E) w)
    (hσsupp : ∀ n, σ n ≠ 0 → (n : ℝ) ≤ E)
    (hσnorm : ∀ n, ‖σ n‖ ≤ (n.divisors.card : ℝ) ^ a) :
    DivisorWellFactorable (j + a + 1) D (w * σ) := by
  intro X Y hX hY hXY
  by_cases horder : X ≤ Y
  · have hEY : E ≤ Y := by nlinarith [mul_le_mul_of_nonneg_right horder (by linarith : 0 ≤ Y)]
    exact convolve_ordered w σ hE hX hY hXY hEY hw hσsupp hσnorm
  · have hEX : E ≤ X := by
      have hYX : Y ≤ X := (lt_of_not_ge horder).le
      nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : 0 ≤ X)]
    obtain ⟨f, g, heq, hfs, hgs, hfn, hgn⟩ := convolve_ordered w σ hE hY hX
      (by simpa only [mul_comm] using hXY) hEX hw hσsupp hσnorm
    exact ⟨g, f, heq.trans (mul_comm _ _), hgs, hfs, hgn, hfn⟩

end

end Erdos287.FactorableUpper
