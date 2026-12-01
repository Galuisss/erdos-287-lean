import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.Prefix

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem sum_positive_multiples {α : Type*} [AddCommMonoid α] (T d : ℕ) (hd : 0 < d) (F : ℕ → α) :
    (∑ r ∈ Icc 1 T, if d ∣ r then F r else 0) = ∑ r ∈ Icc 1 (T / d), F (d * r) := by
  classical
  rw [← sum_filter]
  apply sum_bij (fun r _ ↦ r / d)
  · intro r hr
    have hh := mem_filter.mp hr
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hh.1).1 hh.2) hd,
      Nat.div_le_div_right (mem_Icc.mp hh.1).2⟩
  · intro r hr s hs he
    have hrd := (mem_filter.mp hr).2
    have hsd := (mem_filter.mp hs).2
    exact (Nat.mul_div_cancel' hrd).symm.trans ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' hsd))
  · intro r hr
    refine ⟨d * r, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (mem_Icc.mp hr).1, ?_⟩,
      dvd_mul_right _ _⟩, ?_⟩
    · simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hr).2
    · exact Nat.mul_div_cancel_left r hd
  · intro r hr
    rw [Nat.mul_div_cancel' (mem_filter.mp hr).2]

theorem sum_positive_common_multiples {α : Type*} [AddCommMonoid α]
    (T S d : ℕ) (hd : 0 < d) (F : ℕ → ℕ → α) :
    (∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then F r s else 0) =
      ∑ r ∈ Icc 1 (T / d), ∑ s ∈ Icc 1 (S / d), F (d * r) (d * s) := by
  classical
  have he (r : ℕ) : (∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then F r s else 0) =
      if d ∣ r then ∑ s ∈ Icc 1 S, if d ∣ s then F r s else 0 else 0 := by
    by_cases hr : d ∣ r <;> simp [hr]
  simp_rw [he]
  rw [sum_positive_multiples T d hd]
  exact sum_congr rfl fun r hr ↦ sum_positive_multiples S d hd (F (d * r))

end

end Erdos287.PairPrimeMoment
