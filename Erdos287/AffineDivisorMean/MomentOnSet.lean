import Erdos287.ProgressionDivisors

/-! Progression moments for positive finite subsets with an independent value bound. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical
open Erdos287.ProgressionDivisors

theorem progression_moment_on_set (S : Finset ℕ) (N Y q m h : ℕ) [NeZero q] (a : ZMod q)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hinterval : S ⊆ Finset.Ioc N (N + Y)) (hclass : ∀ n ∈ S, (n : ZMod q) = a)
    (hupper : ∀ n ∈ S, (n : ℝ) ≤ X) (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ S, (n.divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * h / α) * ((Y : ℝ) / q) *
        (q.divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h)) := by
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let D := Finset.Icc 1 ⌊X ^ (α / 2)⌋₊
  let C := (2 : ℝ) ^ (4 * h / α)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcap : 0 ≤ X ^ (α / 2) := by positivity
  have hcapX : X ^ (α / 2) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : α / 2 ≤ 1)).trans_eq (Real.rpow_one _)
  have hcapα : X ^ (α / 2) ≤ X ^ α := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < n := by have := (Finset.mem_Ioc.mp (hinterval hn)).1; omega
  have hD (d : ℕ) (hd : d ∈ D) : 0 < d ∧ (d : ℝ) ≤ X ^ (α / 2) :=
    ⟨(Finset.mem_Icc.mp hd).1, (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le hcap)⟩
  have hDX : D ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(hD d hd).1, Nat.le_floor ((hD d hd).2.trans hcapX)⟩
  have hpoint (n : ℕ) (hn : n ∈ S) : (n.divisors.card : ℝ) ^ h ≤ C *
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X ^ (α / 2)), (d.divisors.card : ℝ) ^ (m * h)) :=
    divisor_pow_le_small_divisor_sum hX hα m h n hm (hpos n hn) (hupper n hn)
  have hcount (d : ℕ) (hd : d ∈ D) : ((S.filter (fun n => d ∣ n)).card : ℝ) ≤
      2 * (Y : ℝ) * q.gcd d / ((q : ℝ) * d) := by
    have hqd : (q : ℝ) * d ≤ Y := by
      have hh := (le_div_iff₀ hqpos).mp ((hD d hd).2.trans (hcapα.trans hdensity))
      simpa only [mul_comm] using hh
    have hsub : S.filter (fun n => d ∣ n) ⊆
        (Finset.Ioc N (N + Y)).filter (fun n : ℕ => (n : ZMod q) = a ∧ d ∣ n) := by
      intro n hn
      have hh := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hinterval hh.1, hclass n hh.1, hh.2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (progression_divisor_card_absorbed N Y q d a (hD d hd).1 hqd)
  have hsum : (∑ d ∈ D, (d.divisors.card : ℝ) ^ (m * h) * ((S.filter (fun n => d ∣ n)).card : ℝ)) ≤
      (2 * (Y : ℝ) / q) * ((q.divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h))) := by
    calc
      _ ≤ ∑ d ∈ D, (d.divisors.card : ℝ) ^ (m * h) *
          (2 * (Y : ℝ) * q.gcd d / ((q : ℝ) * d)) :=
        Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hcount d hd) (by positivity)
      _ = (2 * (Y : ℝ) / q) * (∑ d ∈ D, (d.divisors.card : ℝ) ^ (m * h) * q.gcd d / d) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _hd
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gcd_weighted_divisor_mean (m * h) q (NeZero.pos q) hX1 D hDX) (by positivity)
  calc
    _ ≤ ∑ n ∈ S, C *
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X ^ (α / 2)), (d.divisors.card : ℝ) ^ (m * h)) :=
      Finset.sum_le_sum hpoint
    _ = C * (∑ d ∈ D, (d.divisors.card : ℝ) ^ (m * h) * ((S.filter (fun n => d ∣ n)).card : ℝ)) := by
      rw [← Finset.mul_sum, sum_small_divisors_eq hcap S hpos]
    _ ≤ C * ((2 * (Y : ℝ) / q) *
        ((q.divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h)))) :=
      mul_le_mul_of_nonneg_left hsum hC
    _ = _ := by
      dsimp [C]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring

end Erdos287.AffineDivisorMean
