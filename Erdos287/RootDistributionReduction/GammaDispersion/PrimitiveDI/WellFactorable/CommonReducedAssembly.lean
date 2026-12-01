import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonReducedGeometry
import Erdos287.RootDistributionReduction.GammaDispersion.ShortReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedCommonFixedGcd_sum {E : Type*} [AddCommMonoid E]
    (Ns : Finset ℕ) (hNs : ∀ n ∈ Ns, 0 < n) (B : ℕ) (F : ℕ → ℕ → E) :
    (∑ m ∈ Ns, ∑ n ∈ Ns, if Nat.gcd m n ≤ B then F m n else 0) =
      ∑ d ∈ Icc 1 B, ∑ m ∈ sharedCommonReducedCarrier Ns d,
        ∑ n ∈ sharedCommonReducedCarrier Ns d, if m.Coprime n then F (d * m) (d * n) else 0 := by
  calc
    _ = ∑ p ∈ Ns ×ˢ Ns, if Nat.gcd p.1 p.2 ≤ B then F p.1 p.2 else 0 := (sum_product _ _ _).symm
    _ = ∑ p ∈ sharedCommonTripleCarrier (Ns ×ˢ Ns),
        if Nat.gcd (p.1 * p.2.1) (p.1 * p.2.2) ≤ B then F (p.1 * p.2.1) (p.1 * p.2.2) else 0 :=
      sharedCommonTriple_sum _ _
    _ = ∑ p ∈ sharedCommonTripleCarrier (Ns ×ˢ Ns),
        if p.1 ≤ B then F (p.1 * p.2.1) (p.1 * p.2.2) else 0 := by
      apply sum_congr rfl
      intro p hp
      have hc := (sharedCommonTripleCarrier_mem_iff (Ns ×ˢ Ns)
        (fun q hq ↦ hNs _ (mem_product.mp hq).1) p.1 p.2.1 p.2.2).mp hp
      rw [Nat.gcd_mul_left, hc.2.1.gcd_eq_one, mul_one]
    _ = _ := sharedCommonTriple_sum_fixed_gcd Ns hNs B _

theorem sharedCommonFixedGcd_ordered_sum {E : Type*} [AddCommMonoid E]
    (Ns : Finset ℕ) (hNs : ∀ n ∈ Ns, 0 < n) (B : ℕ) (F : ℕ → ℕ → E) :
    (∑ m ∈ Ns, ∑ n ∈ Ns with n < m, if Nat.gcd m n ≤ B then F m n else 0) =
      ∑ d ∈ Icc 1 B, ∑ m ∈ sharedCommonReducedCarrier Ns d,
        ∑ n ∈ sharedCommonReducedCarrier Ns d with n < m,
          if m.Coprime n then F (d * m) (d * n) else 0 := by
  calc
    _ = ∑ m ∈ Ns, ∑ n ∈ Ns, if Nat.gcd m n ≤ B then (if n < m then F m n else 0) else 0 := by
      apply sum_congr rfl
      intro m hm
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      split_ifs <;> rfl
    _ = ∑ d ∈ Icc 1 B, ∑ m ∈ sharedCommonReducedCarrier Ns d,
        ∑ n ∈ sharedCommonReducedCarrier Ns d,
          if m.Coprime n then (if d * n < d * m then F (d * m) (d * n) else 0) else 0 :=
      sharedCommonFixedGcd_sum Ns hNs B _
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro m hm
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      have he : d * n < d * m ↔ n < m := Nat.mul_lt_mul_left (mem_Icc.mp hd).1
      by_cases hnm : n < m
      · simp only [ite_eq_left hnm, ite_eq_left (he.mpr hnm)]
      · have hmul : ¬d * n < d * m := fun hh ↦ hnm (he.mp hh)
        simp only [ite_eq_right hnm, ite_eq_right hmul, ite_self]

theorem ordered_short_modulus_box_reindex {E : Type*} [AddCommMonoid E]
    (V S m n : ℕ) (hS : 0 < S)
    (hm : m ∈ Ico V (2 * V)) (hn : n ∈ Ico V (2 * V)) (hnm : n < m)
    (F : ℕ → E) :
    (∑ t ∈ (m - n).divisors, if (m - n) / t ∈ Ico S (2 * S) then F t else 0) =
      ∑ t ∈ Icc 1 (V / S), if t ∣ m - n ∧ (m - n) / t ∈ Ico S (2 * S) then F t else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext t
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨htdvd, _⟩, hs⟩
    have ht : 0 < t := Nat.pos_of_dvd_of_pos htdvd (Nat.sub_pos_of_lt hnm)
    have hgap : (m : ℤ) - n = (((m - n) / t : ℕ) : ℤ) * t := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel htdvd, Int.ofNat_sub hnm.le]
    exact ⟨⟨ht, sharedShort_dyadic_gap_quotient_le V S m n t ((m - n) / t) hS hm hn
      (mem_Ico.mp hs).1 hgap⟩, htdvd, hs⟩
  · rintro ⟨⟨ht, _⟩, htdvd, hs⟩
    exact ⟨⟨htdvd, (Nat.sub_pos_of_lt hnm).ne'⟩, hs⟩

theorem ordered_short_matrix_box_reindex {E : Type*} [AddCommMonoid E]
    (Ns : Finset ℕ) (V S : ℕ) (hS : 0 < S) (hNs : Ns ⊆ Ico V (2 * V))
    (F : ℕ → ℕ → ℕ → E)
    (hF : ∀ s ∈ Ico S (2 * S), ∀ m ∈ Ns, ∀ n ∈ Ns, ¬m ≡ n [MOD s] → F s m n = 0) :
    (∑ s ∈ Ico S (2 * S), ∑ m ∈ Ns, ∑ n ∈ Ns with n < m, F s m n) =
      ∑ m ∈ Ns, ∑ t ∈ Icc 1 (V / S), ∑ n ∈ Ns with n < m,
        if t ∣ m - n ∧ (m - n) / t ∈ Ico S (2 * S) then F ((m - n) / t) m n else 0 := by
  rw [ordered_short_matrix_reindex _ _ _ hF]
  apply sum_congr rfl
  intro m hm
  calc
    _ = ∑ n ∈ Ns with n < m, ∑ t ∈ Icc 1 (V / S),
        if t ∣ m - n ∧ (m - n) / t ∈ Ico S (2 * S) then F ((m - n) / t) m n else 0 := by
      apply sum_congr rfl
      intro n hn
      exact ordered_short_modulus_box_reindex V S m n hS (hNs hm)
        (hNs (mem_filter.mp hn).1) (mem_filter.mp hn).2 _
    _ = _ := sum_comm

end
end Erdos287.PairPrimeMoment
