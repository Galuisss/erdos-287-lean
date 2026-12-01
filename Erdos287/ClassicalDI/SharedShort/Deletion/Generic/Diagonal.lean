import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.Counting

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem sum_fiber_card (S T : Finset ℕ) (c : ℕ → ℕ → Prop) [DecidableRel c] :
    (∑ u ∈ S, ((T.filter (c u)).card : ℝ)) =
      ∑ n ∈ T, ((S.filter fun u => c u n).card : ℝ) := by
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_comm

theorem Region.nBox_card {ι : Type*} (R : Region ι) (b : Bool) :
    ((R.nBox b).card : ℝ) ≤ 8 * R.V := by
  have hh : (R.lengthN b : ℝ) ≤ (R.lowerN b + R.lengthN b : ℕ) := by
    exact_mod_cast Nat.le_add_left (R.lengthN b) (R.lowerN b)
  simpa [Region.nBox] using hh.trans (R.n_end_upper b)

theorem Region.diagonal_card {ι : Type*} (R : Region ι) :
    (R.diagonal.card : ℝ) ≤ 10000 * R.M * R.V := by
  have hM := R.M_nonneg
  have hV := R.V_nonneg
  have hc : (R.diagonal.card : ℝ) ≤ ∑ u ∈ Finset.Icc 1 R.uMax,
      ∑ s ∈ R.moduli, ((R.progression false u s).card : ℝ) := by
    simp only [Region.diagonal, Region.domain, Finset.filter_sigma, Finset.card_sigma,
      Nat.cast_sum]
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro s hs
    calc
      _ ≤ ∑ _n ∈ R.progression false u s, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hh : ((R.progression true u s).filter (fun n₂ => n = n₂)).card ≤ 1 :=
          Finset.card_le_one.mpr (by
            intro a ha b hb
            exact (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
        exact_mod_cast hh
      _ = _ := by simp
  have hroot (s : ℕ) (hs : s ∈ R.moduli) (n : ℕ) :
      (((Finset.Icc 1 R.uMax).filter (fun u : ℕ =>
        ((u * n : ℕ) : ZMod s) = (R.root : ZMod s))).card : ℝ) ≤
          8 * R.M / s + 1 := by
    have : NeZero s := ⟨(R.moduli_pos hs).ne'⟩
    have ha := (Finset.mem_filter.mp hs).2
    have hh := product_congruence_card 0 R.uMax s n R.root ha
    have he : (Finset.Icc 1 R.uMax).filter (fun u : ℕ =>
        ((u * n : ℕ) : ZMod s) = (R.root : ZMod s)) =
        (Finset.Ioc 0 (0 + R.uMax)).filter (fun u : ℕ =>
          ((n * u : ℕ) : ZMod s) = (R.root : ZMod s)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_add]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨by omega, h₂⟩, by simpa only [Nat.mul_comm] using h₃⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨by omega, h₂⟩, by simpa only [Nat.mul_comm] using h₃⟩
    rw [he]
    exact hh.trans (add_le_add (div_le_div_of_nonneg_right R.u_range
      (Nat.cast_nonneg s)) le_rfl)
  calc
    _ ≤ ∑ u ∈ Finset.Icc 1 R.uMax, ∑ s ∈ R.moduli,
        ((R.progression false u s).card : ℝ) := hc
    _ = ∑ s ∈ R.moduli, ∑ n ∈ R.nBox false,
        (((Finset.Icc 1 R.uMax).filter (fun u : ℕ =>
          ((u * n : ℕ) : ZMod s) = (R.root : ZMod s))).card : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      exact sum_fiber_card _ _ _
    _ ≤ ∑ s ∈ R.moduli, (8 * R.V) * (8 * R.M / s + 1) := by
      apply Finset.sum_le_sum
      intro s hs
      calc
        _ ≤ ∑ _n ∈ R.nBox false, (8 * R.M / s + 1) :=
          Finset.sum_le_sum (fun n _ => hroot s hs n)
        _ = ((R.nBox false).card : ℝ) * (8 * R.M / s + 1) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (R.nBox_card false)
          (by positivity)
    _ = 8 * R.V * (8 * R.M * (∑ s ∈ R.moduli, (1 : ℝ) / s) + R.moduli.card) := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ ≤ 8 * R.V * (8 * R.M * 32 + 8 * R.S) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left R.moduli_inv_sum (by positivity)) R.moduli_card
    _ ≤ 10000 * R.M * R.V := by
      nlinarith [mul_le_mul_of_nonneg_right R.S_le_M R.V_nonneg,
        mul_nonneg hM hV]

theorem Region.diagonal_weight_sq {ι : Type*} (R : Region ι) :
    (∑ z ∈ R.diagonal, R.indexWeight z) ^ 2 ≤
      10000 * R.M * R.V * R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  exact (R.weighted_subset_sq R.diagonal (Finset.filter_subset _ _)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right R.diagonal_card R.volume_nonneg)
      (Real.exp_nonneg _))

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
