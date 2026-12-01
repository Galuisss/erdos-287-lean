import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorSplit

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedCommonTriple (p : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))

def sharedCommonOriginal (p : ℕ × (ℕ × ℕ)) : ℕ × ℕ := (p.1 * p.2.1, p.1 * p.2.2)

theorem sharedCommonOriginal_triple (p : ℕ × ℕ) : sharedCommonOriginal (sharedCommonTriple p) = p := by
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2))

theorem sharedCommonTriple_injective : Function.Injective sharedCommonTriple :=
  Function.LeftInverse.injective sharedCommonOriginal_triple

def sharedCommonTripleCarrier (P : Finset (ℕ × ℕ)) : Finset (ℕ × (ℕ × ℕ)) := P.image sharedCommonTriple

theorem sharedCommonTriple_sum {E : Type*} [AddCommMonoid E] (P : Finset (ℕ × ℕ)) (F : ℕ × ℕ → E) :
    (∑ p ∈ P, F p) = ∑ p ∈ sharedCommonTripleCarrier P, F (sharedCommonOriginal p) := by
  rw [sharedCommonTripleCarrier, sum_image (fun p hp q hq he ↦ sharedCommonTriple_injective he)]
  apply sum_congr rfl
  intro p hp
  rw [sharedCommonOriginal_triple]

theorem sharedCommonTriple_original (d m n : ℕ) (hd : 0 < d) (hmn : m.Coprime n) :
    sharedCommonTriple (sharedCommonOriginal (d, (m, n))) = (d, (m, n)) := by
  simp only [sharedCommonTriple, sharedCommonOriginal, Nat.gcd_mul_left, hmn.gcd_eq_one, mul_one,
    Nat.mul_div_cancel_left _ hd]

theorem sharedCommonTripleCarrier_mem_iff (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 0 < p.1) (d m n : ℕ) :
    (d, (m, n)) ∈ sharedCommonTripleCarrier P ↔ 0 < d ∧ m.Coprime n ∧ (d * m, d * n) ∈ P := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_image.mp h
    have hd : Nat.gcd p.1 p.2 = d := congrArg Prod.fst he
    have hm : p.1 / Nat.gcd p.1 p.2 = m := congrArg (fun x : ℕ × (ℕ × ℕ) ↦ x.2.1) he
    have hn : p.2 / Nat.gcd p.1 p.2 = n := congrArg (fun x : ℕ × (ℕ × ℕ) ↦ x.2.2) he
    have hd0 := Nat.gcd_pos_of_pos_left p.2 (hP p hp)
    refine ⟨hd ▸ hd0, ?_, ?_⟩
    · rw [← hm, ← hn]
      exact Nat.coprime_div_gcd_div_gcd hd0
    · have horig : sharedCommonOriginal (d, (m, n)) = p := by rw [← he, sharedCommonOriginal_triple]
      change sharedCommonOriginal (d, (m, n)) ∈ P
      rw [horig]
      exact hp
  · rintro ⟨hd, hmn, hp⟩
    exact mem_image.mpr ⟨sharedCommonOriginal (d, (m, n)), hp, sharedCommonTriple_original d m n hd hmn⟩

end

end Erdos287.PairPrimeMoment
