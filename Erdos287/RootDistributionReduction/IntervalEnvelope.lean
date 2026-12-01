import Erdos287.FactorableUpper.IntervalDetection

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

variable {q : ℕ} [NeZero q]

/-- A single envelope for all moving intervals in the short variable. -/
def intervalFrequencyEnvelope (q : ℕ) [NeZero q] (m : ZMod q) : ℝ :=
  if m = 0 then 1 else (m.val : ℝ)⁻¹ + ((q - m.val : ℕ) : ℝ)⁻¹

theorem intervalFrequencyEnvelope_nonneg (m : ZMod q) : 0 ≤ intervalFrequencyEnvelope q m := by
  unfold intervalFrequencyEnvelope
  split_ifs <;> positivity

theorem intervalCoefficient_le_envelope (A : ℤ) {L : ℕ} (hL : L ≤ q) (m : ZMod q) :
    ‖intervalCoefficient q A L m‖ ≤ intervalFrequencyEnvelope q (-m) := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  simp only [intervalCoefficient, norm_mul, norm_inv, Complex.norm_natCast]
  by_cases hm : -m = 0
  · rw [intervalFrequencyEnvelope, ite_eq_left hm, hm]
    calc
      _ ≤ (q : ℝ)⁻¹ * q := mul_le_mul_of_nonneg_left
        ((Kloosterman.intervalFourier_norm_le_length A L 0).trans (by exact_mod_cast hL)) (by positivity)
      _ = _ := inv_mul_cancel₀ hq.ne'
  · rw [intervalFrequencyEnvelope, ite_eq_right hm]
    have hval : 0 < (-m).val := ZMod.val_pos.mpr hm
    have hp := Kloosterman.intervalFourier_norm_le_reciprocals A L (-m).val hval (ZMod.val_lt _)
    rw [ZMod.natCast_zmod_val] at hp
    calc
      _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (((-m).val : ℝ)⁻¹ + ((q - (-m).val : ℕ) : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]

private theorem sum_zmod_val_range (f : ZMod q → ℝ) :
    ∑ m : ZMod q, f m = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ ↦ congrArg f (ZMod.natCast_zmod_val i).symm)

theorem intervalFrequencyEnvelope_l1 :
    (∑ m : ZMod q, intervalFrequencyEnvelope q m) ≤ 3 + 2 * Real.log q := by
  have hq : 0 < q := NeZero.pos q
  rw [sum_zmod_val_range, sum_range_eq_add_Ico _ hq]
  have hzero : intervalFrequencyEnvelope q (0 : ZMod q) = 1 := by simp [intervalFrequencyEnvelope]
  have hpoint (k : ℕ) (hk : k ∈ Ico 1 q) :
      intervalFrequencyEnvelope q (k : ZMod q) = (k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹ := by
    have hkq := (mem_Ico.mp hk).2
    have hk1 := (mem_Ico.mp hk).1
    have hk0 : (k : ZMod q) ≠ 0 := by
      intro hh
      have hval := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt hkq, ZMod.val_zero] at hval
      omega
    rw [intervalFrequencyEnvelope, ite_eq_right hk0, ZMod.val_natCast_of_lt hkq]
  simp only [Nat.cast_zero, hzero]
  have hsum : (∑ k ∈ Ico 1 q, intervalFrequencyEnvelope q (k : ZMod q)) =
      2 * ∑ k ∈ Ico 1 q, (k : ℝ)⁻¹ := by
    rw [sum_congr rfl hpoint, sum_add_distrib,
      sum_Ico_reflect (fun n : ℕ ↦ (n : ℝ)⁻¹) 1 (m := q) (n := q) (by omega)]
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
    ring
  rw [hsum]
  have hh : (∑ k ∈ Ico 1 q, (k : ℝ)⁻¹) ≤ (harmonic q : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    exact sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩) (fun _ _ _ ↦ by positivity)
  have hlog := harmonic_le_one_add_log q
  linarith only [hh, hlog]

theorem neg_intervalFrequencyEnvelope_l1 :
    (∑ m : ZMod q, intervalFrequencyEnvelope q (-m)) ≤ 3 + 2 * Real.log q := by
  have heq := Fintype.sum_equiv (Equiv.neg (ZMod q))
    (fun m ↦ intervalFrequencyEnvelope q (-m)) (intervalFrequencyEnvelope q) (fun m ↦ rfl)
  rw [heq]
  exact intervalFrequencyEnvelope_l1

theorem weighted_complex_sum_sq_le {α : Type*} (S : Finset α) (a z : α → ℂ) (E : α → ℝ)
    (hE : ∀ x ∈ S, ‖a x‖ ≤ E x) :
    ‖∑ x ∈ S, a x * z x‖ ^ 2 ≤ (∑ x ∈ S, E x) * ∑ x ∈ S, E x * ‖z x‖ ^ 2 := by
  have hE0 (x : α) (hx : x ∈ S) : 0 ≤ E x := (norm_nonneg _).trans (hE x hx)
  have htri : ‖∑ x ∈ S, a x * z x‖ ≤ ∑ x ∈ S, ‖a x‖ * ‖z x‖ := by
    simpa only [norm_mul] using norm_sum_le S (fun x ↦ a x * z x)
  apply (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul S hE0 (fun x hx ↦ mul_nonneg (hE0 x hx) (sq_nonneg _))
  intro x hx
  calc
    _ ≤ (E x * ‖z x‖) ^ 2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hE x hx) (norm_nonneg _)) 2
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
