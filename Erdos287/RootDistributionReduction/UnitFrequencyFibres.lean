import Erdos287.RootDistributionReduction.UnitDoubleCompletion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local instance] lcmNeZero

theorem reducedFrequency_eq_iff (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (m₁ n₁ : ZMod q₁) (m₂ n₂ : ZMod q₂) :
    completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ =
      completedRootPairReducedFrequency q₁ q₂ c₁ c₂ n₁ n₂ ↔
    (completedRootPairFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂)) =
      (completedRootPairFrequency q₁ q₂ c₁ c₂ n₁ n₂ : ZMod (Nat.lcm q₁ q₂)) := by
  unfold completedRootPairReducedFrequency
  constructor
  · intro h
    exact ZMod.val_injective (Nat.lcm q₁ q₂) (Int.natCast_inj.mp h)
  · intro h
    exact congrArg (fun x : ZMod (Nat.lcm q₁ q₂) ↦ (x.val : ℤ)) h

theorem frequencyEmbedding_injective (q Q c : ℕ) [NeZero q] [NeZero Q]
    (hqQ : q ∣ Q) (hc : c.Coprime q) :
    Function.Injective (fun m : ZMod q ↦
      (((Q / q : ℕ) : ZMod Q) * (m.val : ZMod Q) * (c : ZMod Q))) := by
  intro m n he
  have hm := stdAddChar_reduction q Q hqQ ((m.val : ℤ) * c) 1
  have hn := stdAddChar_reduction q Q hqQ ((n.val : ℤ) * c) 1
  simp only [map_one, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one] at hm hn
  have hchar : ZMod.stdAddChar (m * (c : ZMod q)) =
      ZMod.stdAddChar (n * (c : ZMod q)) := by
    rw [hm, hn]
    congr 1
    simpa only [mul_assoc] using he
  exact ((ZMod.isUnit_iff_coprime c q).mpr hc).mul_right_cancel
    (ZMod.injective_stdAddChar hchar)

theorem reducedFrequency_left_injective (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (m₂ : ZMod q₂) :
    Function.Injective (fun m₁ : ZMod q₁ ↦
      completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂) := by
  intro m n he
  have hh := (reducedFrequency_eq_iff q₁ q₂ c₁ c₂ m n m₂ m₂).mp he
  simp only [completedRootPairFrequency, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hh
  exact frequencyEmbedding_injective q₁ (Nat.lcm q₁ q₂) c₁
    (Nat.dvd_lcm_left q₁ q₂) hc₁ (add_right_cancel hh)

theorem reducedFrequency_right_injective (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₂ : c₂.Coprime q₂) (m₁ : ZMod q₁) :
    Function.Injective (fun m₂ : ZMod q₂ ↦
      completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂) := by
  intro m n he
  have hh := (reducedFrequency_eq_iff q₁ q₂ c₁ c₂ m₁ m₁ m n).mp he
  simp only [completedRootPairFrequency, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hh
  exact frequencyEmbedding_injective q₂ (Nat.lcm q₁ q₂) c₂
    (Nat.dvd_lcm_right q₁ q₂) hc₂ (add_left_cancel hh)

def reducedFrequencyFibre (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂] (b : ℤ) :
    Finset (ZMod q₁ × ZMod q₂) := by
  classical
  exact univ.filter fun p ↦ completedRootPairReducedFrequency q₁ q₂ c₁ c₂ p.1 p.2 = b

theorem reducedFrequencyFibre_fst_injOn (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₂ : c₂.Coprime q₂) (b : ℤ) :
    Set.InjOn Prod.fst (↑(reducedFrequencyFibre q₁ q₂ c₁ c₂ b) : Set (ZMod q₁ × ZMod q₂)) := by
  classical
  rintro ⟨m₁, m₂⟩ hm ⟨n₁, n₂⟩ hn he
  change m₁ = n₁ at he
  subst n₁
  congr 1
  exact reducedFrequency_right_injective q₁ q₂ c₁ c₂ hc₂ m₁
    ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

theorem reducedFrequencyFibre_snd_injOn (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (b : ℤ) :
    Set.InjOn Prod.snd (↑(reducedFrequencyFibre q₁ q₂ c₁ c₂ b) : Set (ZMod q₁ × ZMod q₂)) := by
  classical
  rintro ⟨m₁, m₂⟩ hm ⟨n₁, n₂⟩ hn he
  change m₂ = n₂ at he
  subst n₂
  congr 1
  exact reducedFrequency_left_injective q₁ q₂ c₁ c₂ hc₁ m₂
    ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

theorem finite_matching_energy {α β : Type*} [Fintype α] [Fintype β]
    (S : Finset (α × β)) (A : α → ℂ) (B : β → ℂ)
    (hfst : Set.InjOn Prod.fst (↑S : Set (α × β))) (hsnd : Set.InjOn Prod.snd (↑S : Set (α × β))) :
    (∑ p ∈ S, ‖A p.1‖ * ‖B p.2‖) ^ 2 ≤
      (∑ a, ‖A a‖ ^ 2) * ∑ b, ‖B b‖ ^ 2 := by
  classical
  have hA : (∑ p ∈ S, ‖A p.1‖ ^ 2) ≤ ∑ a, ‖A a‖ ^ 2 := by
    rw [← sum_image (f := fun a ↦ ‖A a‖ ^ 2) hfst]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have hB : (∑ p ∈ S, ‖B p.2‖ ^ 2) ≤ ∑ b, ‖B b‖ ^ 2 := by
    rw [← sum_image (f := fun b ↦ ‖B b‖ ^ 2) hsnd]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  exact (sum_mul_sq_le_sq_mul_sq S (fun p ↦ ‖A p.1‖) (fun p ↦ ‖B p.2‖)).trans
    (mul_le_mul hA hB (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Each actual reduced-frequency fibre is a partial matching of the two
independent short columns. -/
theorem reducedFrequencyFibre_energy (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (b : ℤ)
    (A : ZMod q₁ → ℂ) (B : ZMod q₂ → ℂ) :
    (∑ p ∈ reducedFrequencyFibre q₁ q₂ c₁ c₂ b, ‖A p.1‖ * ‖B p.2‖) ^ 2 ≤
      (∑ m, ‖A m‖ ^ 2) * ∑ m, ‖B m‖ ^ 2 :=
  finite_matching_energy _ A B (reducedFrequencyFibre_fst_injOn _ _ _ _ hc₂ b)
    (reducedFrequencyFibre_snd_injOn _ _ _ _ hc₁ b)

end

end Erdos287.PairPrimeMoment
