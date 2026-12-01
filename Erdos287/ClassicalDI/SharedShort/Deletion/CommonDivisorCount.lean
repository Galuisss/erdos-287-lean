import Erdos287.ClassicalDI.SharedShort.Deletion.CoefficientBudgets
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.CommonDivisorCount

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem Generic.Region.commonDivisor_card {ι : Type*} (R : Generic.Region ι) (p : ℕ) (hp : 0 < p) :
    ((R.commonMultiple p).card : ℝ) ≤
      10000 * (R.volume / (p : ℝ) ^ 2 + R.M * R.V / p) := by
  have hM := R.M_nonneg
  have hV := R.V_nonneg
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  let first := (R.nBox false).filter (fun n => p ∣ n)
  let roots (s n : ℕ) : Finset ℕ := by
    letI : DecidableEq (ZMod s) := ZMod.decidableEq s
    exact (Finset.Icc 1 R.uMax).filter
      (fun u : ℕ => ((u * n : ℕ) : ZMod s) = (R.root : ZMod s))
  have hc : ((R.commonMultiple p).card : ℝ) =
      ∑ s ∈ R.moduli, ∑ n ∈ first, ∑ u ∈ roots s n,
        (((R.progression true u s).filter (fun n₂ => p ∣ n₂)).card : ℝ) := by
    simp only [Generic.Region.commonMultiple, Generic.Region.domain, Finset.filter_sigma, Finset.card_sigma,
      Nat.cast_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    letI : DecidableEq (ZMod s) := ZMod.decidableEq s
    have hprog (u : ℕ) : R.progression false u s =
        (R.nBox false).filter (fun n : ℕ => ((u * n : ℕ) : ZMod s) = (R.root : ZMod s)) := by
      rfl
    simp_rw [hprog]
    rw [sum_fiber]
    simp only [first, roots, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hpn : p ∣ n
    · simp only [hpn, true_and, ite_true]
    · simp only [hpn, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
        ite_false, ite_self, Finset.sum_const_zero]
  have hroot (s : ℕ) (hs : s ∈ R.moduli) (n : ℕ) :
      ((roots s n).card : ℝ) ≤ 8 * R.M / s + 1 := by
    letI : DecidableEq (ZMod s) := ZMod.decidableEq s
    have : NeZero s := ⟨(R.moduli_pos hs).ne'⟩
    have hh := product_congruence_card 0 R.uMax s n R.root (Finset.mem_filter.mp hs).2
    have he : roots s n = (Finset.Ioc 0 (0 + R.uMax)).filter (fun u : ℕ =>
        ((n * u : ℕ) : ZMod s) = (R.root : ZMod s)) := by
      ext u
      simp only [roots, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_add]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨by omega, h₂⟩, by simpa only [Nat.mul_comm] using h₃⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨by omega, h₂⟩, by simpa only [Nat.mul_comm] using h₃⟩
    rw [he]
    exact hh.trans (add_le_add (div_le_div_of_nonneg_right R.u_range
        (Nat.cast_nonneg s)) le_rfl)
  have hsecond (s : ℕ) (hs : s ∈ R.moduli) (n : ℕ) (hn : n ∈ first)
      (u : ℕ) (hu : u ∈ roots s n) :
      (((R.progression true u s).filter (fun n₂ => p ∣ n₂)).card : ℝ) ≤
        8 * R.V / ((s : ℝ) * p) + 1 := by
    letI : DecidableEq (ZMod s) := ZMod.decidableEq s
    have : NeZero s := ⟨(R.moduli_pos hs).ne'⟩
    have ha := (Finset.mem_filter.mp hs).2
    have hu' := (Finset.mem_filter.mp hu).2
    have huc := coprime_of_product_congruence u s n R.root ha hu'
    have hnc : n.Coprime s := coprime_of_product_congruence n s u R.root ha
      (by simpa only [Nat.mul_comm] using hu')
    have hpc : p.Coprime s := hnc.of_dvd_left (Finset.mem_filter.mp hn).2
    have hh := product_congruence_divisor_card (R.lowerN true) (R.lengthN true)
      s u p R.root huc hpc
    have he : (R.progression true u s).filter (fun n₂ => p ∣ n₂) =
        (Finset.Ioc (R.lowerN true) (R.lowerN true + R.lengthN true)).filter
          (fun n₂ : ℕ => ((u * n₂ : ℕ) : ZMod s) = (R.root : ZMod s) ∧ p ∣ n₂) := by
      ext n₂
      simp [Generic.Region.progression, dispersionProgression, and_assoc]
    rw [he]
    exact hh.trans (add_le_add (div_le_div_of_nonneg_right
      ((by exact_mod_cast Nat.le_add_left (R.lengthN true) (R.lowerN true) :
        (R.lengthN true : ℝ) ≤ (R.lowerN true + R.lengthN true : ℕ)).trans
        (R.n_end_upper true)) (by positivity)) le_rfl)
  have hcount : ((R.commonMultiple p).card : ℝ) ≤
      (8 * R.V / p) * ∑ s ∈ R.moduli,
        (8 * R.M / s + 1) * (8 * R.V / ((s : ℝ) * p) + 1) := by
    rw [hc]
    calc
      _ ≤ ∑ s ∈ R.moduli, ∑ _n ∈ first,
          (8 * R.M / s + 1) * (8 * R.V / ((s : ℝ) * p) + 1) := by
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro n hn
        calc
          _ ≤ ∑ _u ∈ roots s n, (8 * R.V / ((s : ℝ) * p) + 1) :=
            Finset.sum_le_sum (fun u hu => hsecond s hs n hn u hu)
          _ = ((roots s n).card : ℝ) * (8 * R.V / ((s : ℝ) * p) + 1) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hroot s hs n) (by positivity)
      _ = (first.card : ℝ) * ∑ s ∈ R.moduli,
          (8 * R.M / s + 1) * (8 * R.V / ((s : ℝ) * p) + 1) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (R.nBox_multiples_card p hp)
        (Finset.sum_nonneg (fun s hs => by positivity))
  have hinner : (∑ s ∈ R.moduli,
        (8 * R.M / s + 1) * (8 * R.V / ((s : ℝ) * p) + 1)) ≤
      512 * R.M * R.V / (R.S * p) + 256 * R.M + 256 * R.V / p + 8 * R.S := by
    calc
      _ = (64 * R.M * R.V / p) * (∑ s ∈ R.moduli, (1 : ℝ) / (s : ℝ) ^ 2) +
          (8 * R.M + 8 * R.V / p) * (∑ s ∈ R.moduli, (1 : ℝ) / s) + R.moduli.card := by
        have hcard : (R.moduli.card : ℝ) = ∑ _s ∈ R.moduli, (1 : ℝ) := by simp
        rw [hcard]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s hs
        ring
      _ ≤ (64 * R.M * R.V / p) * (8 / R.S) +
          (8 * R.M + 8 * R.V / p) * 32 + 8 * R.S := by
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left R.moduli_inv_sq_sum (by positivity))
          (mul_le_mul_of_nonneg_left R.moduli_inv_sum (by positivity))) R.moduli_card
      _ = _ := by ring
  have hfinal : (8 * R.V / p) *
      (512 * R.M * R.V / (R.S * p) + 256 * R.M + 256 * R.V / p + 8 * R.S) ≤
      10000 * (R.volume / (p : ℝ) ^ 2 + R.M * R.V / p) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hVM := mul_le_mul_of_nonneg_right R.V_le_M hV
    have hSM := mul_le_mul_of_nonneg_right R.S_le_M hV
    have hmain : 0 ≤ R.volume / (p : ℝ) ^ 2 := div_nonneg R.volume_nonneg (sq_nonneg _)
    have htail : 0 ≤ R.M * R.V / p := by positivity
    have hvterm : R.V ^ 2 / (p : ℝ) ^ 2 ≤ R.M * R.V / p := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hpR) hpR).mpr
      have hpp := mul_le_mul_of_nonneg_left hp1 (mul_nonneg hM hV)
      nlinarith only [hVM, hpp, hpR]
    have hsterm : R.S * R.V / p ≤ R.M * R.V / p :=
      div_le_div_of_nonneg_right hSM hpR.le
    have he : (8 * R.V / p) *
        (512 * R.M * R.V / (R.S * p) + 256 * R.M + 256 * R.V / p + 8 * R.S) =
        4096 * (R.volume / (p : ℝ) ^ 2) + 2048 * (R.M * R.V / p) +
          2048 * (R.V ^ 2 / (p : ℝ) ^ 2) + 64 * (R.S * R.V / p) := by
      unfold Generic.Region.volume
      ring
    rw [he]
    linarith only [hvterm, hsterm, hmain, htail]
  exact hcount.trans ((mul_le_mul_of_nonneg_left hinner (by positivity)).trans hfinal)
end
end Erdos287.ClassicalDI.SharedShort.Deletion
