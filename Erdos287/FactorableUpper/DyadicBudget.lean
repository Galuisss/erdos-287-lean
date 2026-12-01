import Erdos287.FactorableUpper.Capacity

/-! Passing the Rosser prefix budget from a witness string to its dyadic box. -/

namespace Erdos287.FactorableUpper

theorem capacityBudget_mono_level {D E c : ℝ} (hDE : D ≤ E) {us : List ℝ}
    (h : capacityBudget D c us) : capacityBudget E c us := by
  induction us generalizing c with
  | nil => trivial
  | cons u us ih => exact ⟨h.1.trans hDE, ih h.2⟩

theorem capacityBudget_mono_start {D c d : ℝ} (hcd : c ≤ d) {us : List ℝ}
    (hus : ∀ u ∈ us, 0 ≤ u) (h : capacityBudget D d us) : capacityBudget D c us := by
  induction us generalizing c d with
  | nil => trivial
  | cons u us ih =>
    have hu := hus u (by simp)
    refine ⟨?_, ih (mul_le_mul_of_nonneg_right hcd hu) (fun v hv => hus v (by simp [hv])) h.2⟩
    exact (mul_le_mul_of_nonneg_right hcd (sq_nonneg u)).trans h.1

private lemma forall₂_left_nonneg {us ps : List ℝ}
    (hrel : List.Forall₂ (fun U p => 0 ≤ U ∧ 0 ≤ p ∧ U ≤ 2 * p) us ps) :
    ∀ U ∈ us, 0 ≤ U := by
  induction hrel with
  | nil => simp
  | cons hpair hrest ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hpair.1
    · exact ih v hv

theorem capacityBudget_dyadic {us ps : List ℝ}
    (hrel : List.Forall₂ (fun U p => 0 ≤ U ∧ 0 ≤ p ∧ U ≤ 2 * p) us ps)
    {D c : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ c) (h : capacityBudget D c ps) :
    capacityBudget ((2 : ℝ) ^ (us.length + 1) * D) c us := by
  induction hrel generalizing c with
  | nil => trivial
  | @cons U p us ps hUp hrel ih =>
    obtain ⟨hU0, hp0, hUp⟩ := hUp
    obtain ⟨hh, ht⟩ := h
    constructor
    · have hsq : U ^ 2 ≤ 4 * p ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_left hsq hc
      have hpow : (4 : ℝ) ≤ 2 ^ (us.length + 2) := by
        calc
          4 = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      have hg := mul_le_mul_of_nonneg_right hpow hD
      simpa only [List.length_cons, Nat.add_assoc] using
        (show c * U ^ 2 ≤ 2 ^ (us.length + 2) * D by nlinarith)
    · have hi := ih (mul_nonneg hc hp0) ht
      have hs := capacityBudget_scale (by norm_num : (0 : ℝ) ≤ 2) hi
      have hstart : c * U ≤ 2 * (c * p) := by nlinarith
      have hnonneg : ∀ U ∈ us, 0 ≤ U := forall₂_left_nonneg hrel
      have hm := capacityBudget_mono_start hstart hnonneg hs
      convert hm using 1 <;> simp only [List.length_cons, Nat.add_assoc, pow_succ] <;> ring

end Erdos287.FactorableUpper
