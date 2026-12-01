import Erdos287.RootDistributionReduction.GammaDispersion.SquarePhase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem divisor_quotient_sum {γ : Type*} [AddCommMonoid γ] (j : ℕ) (hj : j ≠ 0) (F : ℕ → γ) :
    (∑ s ∈ j.divisors, F s) = ∑ t ∈ j.divisors, F (j / t) := by
  symm
  apply sum_bij (fun t ht ↦ j / t)
  · intro t ht
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ht), hj⟩
  · intro t ht u hu he
    have hh := congrArg (fun v : ℕ ↦ j / v) he
    simpa only [Nat.div_div_self (Nat.dvd_of_mem_divisors ht) hj,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hu) hj] using hh
  · intro s hs
    refine ⟨j / s, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hs), hj⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hs) hj
  · intro t ht
    rfl

/-- The genuine common short modulus is replaced by the divisor of the original
short-variable difference. All literal carrier conditions remain in F and S. -/
theorem ordered_short_modulus_reindex {γ : Type*} [AddCommMonoid γ]
    (S : Finset ℕ) (F : ℕ → γ) (m n : ℕ) (hnm : n < m)
    (hF : ∀ s ∈ S, ¬ m ≡ n [MOD s] → F s = 0) :
    (∑ s ∈ S, F s) = ∑ t ∈ (m - n).divisors, if (m - n) / t ∈ S then F ((m - n) / t) else 0 := by
  have hj : m - n ≠ 0 := (Nat.sub_pos_of_lt hnm).ne'
  have hmod (s : ℕ) : (m ≡ n [MOD s]) ↔ s ∣ m - n := by
    constructor
    · intro h
      exact (Nat.modEq_iff_dvd' hnm.le).mp h.symm
    · intro h
      exact ((Nat.modEq_iff_dvd' hnm.le).mpr h).symm
  calc
    _ = ∑ s ∈ S, if s ∣ m - n then F s else 0 := by
      apply sum_congr rfl
      intro s hs
      by_cases hd : s ∣ m - n
      · rw [ite_eq_left hd]
      · rw [ite_eq_right hd]
        exact hF s hs (fun h ↦ hd ((hmod s).mp h))
    _ = ∑ s ∈ (m - n).divisors, if s ∈ S then F s else 0 := by
      rw [← sum_filter, ← sum_filter]
      apply sum_congr _ (fun s hs ↦ rfl)
      ext s
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hs, hd⟩
        exact ⟨⟨hd, hj⟩, hs⟩
      · rintro ⟨⟨hd, _⟩, hs⟩
        exact ⟨hs, hd⟩
    _ = _ := divisor_quotient_sum (m - n) hj _

theorem ordered_short_matrix_reindex {γ : Type*} [AddCommMonoid γ]
    (S V : Finset ℕ) (F : ℕ → ℕ → ℕ → γ)
    (hF : ∀ s ∈ S, ∀ m ∈ V, ∀ n ∈ V, ¬ m ≡ n [MOD s] → F s m n = 0) :
    (∑ s ∈ S, ∑ m ∈ V, ∑ n ∈ V with n < m, F s m n) =
      ∑ m ∈ V, ∑ n ∈ V with n < m, ∑ t ∈ (m - n).divisors,
        if (m - n) / t ∈ S then F ((m - n) / t) m n else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  exact ordered_short_modulus_reindex S (fun s ↦ F s m n) m n (mem_filter.mp hn).2
    (fun s hs ↦ hF s hs m hm n (mem_filter.mp hn).1)

end

end Erdos287.PairPrimeMoment
