import Erdos287.ZeroMomentMellin.GlobalBound

namespace Erdos287.SinglePrimeMoment

noncomputable section

open ZeroMomentMellin

def divisorFactorPair (x : Σ n : ℕ, n.divisors) : ℕ × ℕ := (x.2.val, x.1 / x.2.val)

theorem divisorFactorPair_mul (x : Σ n : ℕ, n.divisors) :
    (divisorFactorPair x).1 * (divisorFactorPair x).2 = x.1 :=
  Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.2.property)

theorem divisorFactorPair_injective : Function.Injective divisorFactorPair := by
  intro x y h
  have hn : x.1 = y.1 := by rw [← divisorFactorPair_mul x, ← divisorFactorPair_mul y, h]
  cases x with
  | mk n d =>
    cases y with
    | mk m e =>
      dsimp only at hn
      subst m
      congr 1
      apply Subtype.ext
      exact congrArg Prod.fst h

theorem divisor_rpow_sigma {ε : ℝ} (hε : 0 < ε) :
    Summable (fun x : Σ n : ℕ, n.divisors ↦ (x.1 : ℝ) ^ (-1 - ε)) := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 - ε)) := Real.summable_nat_rpow.mpr (by linarith)
  have hp := hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  apply (hp.comp_injective divisorFactorPair_injective).congr
  intro x
  dsimp only [Function.comp_def]
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, divisorFactorPair_mul]

theorem divisor_rpow_summable {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) * (n : ℝ) ^ (-1 - ε)) := by
  have hs := ((summable_sigma_of_nonneg (fun x : Σ n : ℕ, n.divisors ↦
    (by positivity : 0 ≤ (x.1 : ℝ) ^ (-1 - ε)))).mp (divisor_rpow_sigma hε)).2
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using hs

theorem divisor_rpow_tsum_bound {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-1 - ε)) ≤ (2 + ε⁻¹) ^ 2 := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 - ε)) := Real.summable_nat_rpow.mpr (by linarith)
  have hp := hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have ht := tsum_comp_le_tsum_of_inj hp (fun _ ↦ by positivity) divisorFactorPair_injective
  have hid : (∑' x : Σ n : ℕ, n.divisors,
      ((divisorFactorPair x).1 : ℝ) ^ (-1 - ε) * ((divisorFactorPair x).2 : ℝ) ^ (-1 - ε)) =
      ∑' n : ℕ, (n.divisors.card : ℝ) * (n : ℝ) ^ (-1 - ε) := by
    have hf : (fun x : Σ n : ℕ, n.divisors ↦
      ((divisorFactorPair x).1 : ℝ) ^ (-1 - ε) * ((divisorFactorPair x).2 : ℝ) ^ (-1 - ε)) =
      (fun x : Σ n : ℕ, n.divisors ↦ (x.1 : ℝ) ^ (-1 - ε)) := by
      funext x
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, divisorFactorPair_mul]
    rw [hf, (divisor_rpow_sigma hε).tsum_sigma]
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  dsimp only [Function.comp_def] at ht
  rw [hid, ← hs.tsum_mul_tsum hs hp] at ht
  exact ht.trans (by
    have hn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-1 - ε) := tsum_nonneg (fun _ ↦ by positivity)
    simpa only [pow_two] using mul_le_mul (rpow_series_le_two_add_inv hε)
      (rpow_series_le_two_add_inv hε) hn (by positivity : 0 ≤ 2 + ε⁻¹))

theorem le_totient_mul_divisor_card (n : ℕ) : n ≤ n.totient * n.divisors.card := by
  by_cases hn : n = 0
  · simp [hn]
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := Finset.sum_le_sum fun d hd ↦
      Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp; ring

def totientSeries (ε : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-ε) / (n.totient : ℝ)

theorem totientSeries_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ totientSeries ε n := by unfold totientSeries; positivity

theorem totientSeries_le_divisor_rpow (ε : ℝ) (n : ℕ) :
    totientSeries ε n ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (-1 - ε) := by
  by_cases hn : n = 0
  · simp [hn, totientSeries]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφ0 : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hratio : 1 / (n.totient : ℝ) ≤ (n.divisors.card : ℝ) / n := by
    apply (div_le_div_iff₀ hφ0 hn0).mpr
    simpa only [one_mul, mul_one, mul_comm] using (by exact_mod_cast le_totient_mul_divisor_card n :
      (n : ℝ) ≤ n.totient * n.divisors.card)
  calc
    _ ≤ (n : ℝ) ^ (-ε) * ((n.divisors.card : ℝ) / n) := by
      simpa only [totientSeries, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (n : ℝ) ^ (-ε))
    _ = _ := by
      rw [show -1 - ε = -ε - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]
      ring

theorem totientSeries_summable {ε : ℝ} (hε : 0 < ε) : Summable (totientSeries ε) :=
  (divisor_rpow_summable hε).of_nonneg_of_le (totientSeries_nonneg ε) (totientSeries_le_divisor_rpow ε)

theorem totientSeries_tsum_bound {ε : ℝ} (hε : 0 < ε) :
    (∑' n, totientSeries ε n) ≤ (2 + ε⁻¹) ^ 2 :=
  ((totientSeries_summable hε).tsum_le_tsum (totientSeries_le_divisor_rpow ε)
    (divisor_rpow_summable hε)).trans (divisor_rpow_tsum_bound hε)

end

end Erdos287.SinglePrimeMoment
