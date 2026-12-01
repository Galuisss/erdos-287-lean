import Erdos287.FactorableUpper.Capacity
import ChenTheorem.Lemma9.LinearSieve.RosserWeights
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Every actual surviving Rosser string satisfies the two-capacity prefix budget. -/

namespace Erdos287.FactorableUpper

open Chen.LinearSieve

theorem rosserTerms_capacity (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (z : ℕ) (upper : Bool) (D : ℝ) {ps : List ℕ} (hps : ps ∈ rosserTerms P z upper D) :
    capacityBudget D 1 (ps.map (fun p : ℕ => (p : ℝ))) := by
  induction z using Nat.strong_induction_on generalizing upper D ps with
  | h z ih =>
    rw [rosserTerms] at hps
    split_ifs at hps with hstop
    · simp at hps
    · rcases List.mem_cons.mp hps with rfl | hps
      · trivial
      · rcases List.mem_flatMap.mp hps with ⟨p, hpfin, hpm⟩
        split_ifs at hpm with hpP
        · rcases List.mem_map.mp hpm with ⟨qs, hqs, rfl⟩
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hpP
          have hp0 : (0 : ℝ) < p := by linarith
          have hhead : (p : ℝ) ^ 2 ≤ D := by
            cases upper
            · have hz : (z : ℝ) ^ 2 < D := by simpa using hstop
              have hpz : (p : ℝ) < z := by exact_mod_cast p.isLt
              nlinarith
            · have hc : (p : ℝ) ^ 2 < D / p := rosserTerms_lower_level (by simpa using hqs)
              have hm := (lt_div_iff₀ hp0).mp hc
              nlinarith [mul_nonneg (sq_nonneg (p : ℝ))
                (show 0 ≤ (p : ℝ) - 1 by linarith)]
          have hchild := ih p p.isLt (!upper) (D / p) hqs
          have htail := capacityBudget_scale hp0.le hchild
          have hcancel : (p : ℝ) * (D / p) = D := by field_simp
          rw [hcancel, mul_one] at htail
          change (1 * (p : ℝ) ^ 2 ≤ D) ∧
            capacityBudget D (1 * (p : ℝ)) (qs.map (fun q : ℕ => (q : ℝ)))
          exact ⟨by simpa using hhead, by simpa using htail⟩
        · simp at hpm

theorem rosserTerms_prefix_budget (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (z : ℕ) (D : ℝ) {ps : List ℕ} (hps : ps ∈ rosserTerms P z true D)
    (i : ℕ) (hi : i < ps.length) :
    (((ps.take i).map (fun p : ℕ => (p : ℝ))).prod) * (ps[i] : ℝ) ^ 2 ≤ D := by
  have h := (capacityBudget_iff_prefix D 1 _).mp (rosserTerms_capacity P hP z true D hps)
  have ht := h i (by simpa using hi)
  rw [List.getElem_map] at ht
  simpa only [List.map_take, one_mul] using ht

theorem rosserTerms_length_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) (upper : Bool) {D N : ℝ} (hD : 1 < D) (hDN : D ≤ N) (hN : 1 < N)
    (B : ℕ) (hB : 0 < B) (hsmall : ∀ p ∈ P, N ^ (1 / (B : ℝ)) ≤ p)
    {ps : List ℕ} (hps : ps ∈ rosserTerms P z upper D) : ps.length ≤ B := by
  have hN0 : 0 < N := by linarith
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hlogN := Real.log_pos hN
  have hprime (p : ℕ) (hp : p ∈ ps) : p.Prime :=
    hP p (mem_rosserTerms_factors P z upper D hps p hp).1
  have hprod0 : (0 : ℝ) < ps.prod := by
    exact_mod_cast List.prod_pos (fun p hp => (hprime p hp).pos)
  have hprodN : (ps.prod : ℝ) < N :=
    (mem_rosserTerms_prod_lt P (fun p hp => (hP p hp).two_le) z upper D hD hps).trans_le hDN
  have hlogprod : Real.log (ps.prod : ℝ) = (ps.map (fun p : ℕ => Real.log (p : ℝ))).sum := by
    rw [Nat.cast_list_prod, Real.log_list_prod]
    · simp only [List.map_map, Function.comp_def]
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact Nat.cast_ne_zero.mpr (hprime p hp).ne_zero
  have hpoint : ∀ p ∈ ps, Real.log N / (B : ℝ) ≤ Real.log (p : ℝ) := by
    intro p hp
    have h := Real.log_le_log (Real.rpow_pos_of_pos hN0 _)
      (hsmall p (mem_rosserTerms_factors P z upper D hps p hp).1)
    rw [Real.log_rpow hN0] at h
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using h
  have hs : (ps.map (fun _ : ℕ => Real.log N / (B : ℝ))).sum ≤
      (ps.map (fun p : ℕ => Real.log (p : ℝ))).sum := List.sum_le_sum hpoint
  rw [List.map_const'] at hs
  simp only [List.sum_replicate, nsmul_eq_mul, ← hlogprod] at hs
  have hlt := Real.log_lt_log hprod0 hprodN
  have hh : (ps.length : ℝ) * Real.log N / (B : ℝ) < Real.log N := by
    simpa only [mul_div_assoc] using hs.trans_lt hlt
  have hm := (div_lt_iff₀ hB0).mp hh
  have hlength : (ps.length : ℝ) < B :=
    (mul_lt_mul_iff_left₀ hlogN).mp (by simpa only [mul_comm] using hm)
  exact (by exact_mod_cast hlength : ps.length < B).le

end Erdos287.FactorableUpper
