import Erdos287.BombieriVinogradov

/-! Elementary bounds for the actual weighted prime progression discrepancy. -/

namespace Erdos287.WeightedBV

open scoped Classical
open _root_.BombieriVinogradov.WeightedBombieriVinogradov
open Erdos287.BombieriVinogradov

theorem residue_card_le (N q : ℕ) [NeZero q] (a : ZMod q) :
    ((Finset.Icc 1 N).filter (fun n : ℕ => a = (n : ZMod q))).card ≤ N / q + 1 := by
  classical
  calc
    _ ≤ (Finset.range (N / q + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun n : ℕ => n / q)
      · intro n hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
      · intro n hn m hm hnm
        have hcast : (n : ZMod q) = (m : ZMod q) :=
          (Finset.mem_filter.mp hn).2.symm.trans (Finset.mem_filter.mp hm).2
        have hmod : n % q = m % q := by
          simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
        have hn' := Nat.mod_add_div n q
        have hm' := Nat.mod_add_div m q
        dsimp only at hnm
        rw [hnm, hmod] at hn'
        omega
    _ = _ := Finset.card_range _

theorem psiProgression_nonneg (N q : ℕ) (a : ZMod q) : 0 ≤ psiProgression N q a := by
  apply Finset.sum_nonneg
  intro n _hn
  split_ifs <;> positivity

theorem psiProgression_le_count_log {X : ℝ} (hX : 1 ≤ X)
    (q : ℕ) [NeZero q] (a : ZMod q) :
    psiProgression ⌊X⌋₊ q a ≤ (X / q + 1) * Real.log X := by
  classical
  have hlX := Real.log_nonneg hX
  calc
    _ = ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => a = (n : ZMod q)),
        ArithmeticFunction.vonMangoldt n := by
      simp only [Finset.sum_filter, psiProgression]
      apply Finset.sum_congr rfl
      intro n _hn
      split_ifs <;> rfl
    _ ≤ ∑ _n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => a = (n : ZMod q)), Real.log X := by
      apply Finset.sum_le_sum
      intro n hn
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hnI.1)
          ((Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (by linarith : 0 ≤ X))))
    _ = (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => a = (n : ZMod q))).card : ℝ) * Real.log X := by
      simp
    _ ≤ ((⌊X⌋₊ / q : ℕ) + 1 : ℝ) * Real.log X := by
      gcongr
      exact_mod_cast residue_card_le ⌊X⌋₊ q a
    _ ≤ (X / q + 1) * Real.log X := by
      apply mul_le_mul_of_nonneg_right _ hlX
      have hd : ((⌊X⌋₊ / q : ℕ) : ℝ) ≤ X / q :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right
          (Nat.floor_le (by linarith : 0 ≤ X)) (Nat.cast_nonneg _))
      linarith

theorem progressionDiscrepancy_nonneg (X : ℝ) (q : ℕ) [NeZero q] :
    0 ≤ progressionDiscrepancy X q := by
  unfold progressionDiscrepancy
  have hh := le_ciSup (Set.finite_range (fun a : (ZMod q)ˣ =>
    |psiProgression ⌊X⌋₊ q (a : ZMod q) - X / (q.totient : ℝ)|)).bddAbove (1 : (ZMod q)ˣ)
  exact (abs_nonneg _).trans hh

theorem progressionDiscrepancy_trivial {X : ℝ} (hX : 1 ≤ Real.log X)
    (q : ℕ) [NeZero q] (hq : (q : ℝ) ≤ X) :
    progressionDiscrepancy X q ≤ 3 * X * Real.log X / q.totient := by
  have hX1 : 1 ≤ X := by
    have := Real.log_le_sub_one_of_pos ((Nat.cast_pos.mpr (NeZero.pos q)).trans_le hq)
    linarith
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hqφ : X / q ≤ X / q.totient :=
    div_le_div_of_nonneg_left (by linarith) hφ hφq
  have h1q : 1 ≤ X / q := (le_div_iff₀ hqpos).mpr (by simpa using hq)
  have hscale : 0 ≤ X / q.totient := by positivity
  unfold progressionDiscrepancy
  apply ciSup_le
  intro a
  have hp0 := psiProgression_nonneg ⌊X⌋₊ q (a : ZMod q)
  have hp := psiProgression_le_count_log hX1 q (a : ZMod q)
  have hφlog : X / q.totient ≤ (X / q.totient) * Real.log X :=
    le_mul_of_one_le_right hscale hX
  have hLpos : 0 ≤ Real.log X := by linarith
  have hcompare := mul_le_mul_of_nonneg_right hqφ hLpos
  have habs : |psiProgression ⌊X⌋₊ q (a : ZMod q) - X / q.totient| ≤
      psiProgression ⌊X⌋₊ q (a : ZMod q) + X / q.totient :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hlogone := mul_le_mul_of_nonneg_right h1q hLpos
  have heq : 3 * X * Real.log X / q.totient = 3 * ((X / q.totient) * Real.log X) := by ring
  rw [heq]
  nlinarith

end Erdos287.WeightedBV
