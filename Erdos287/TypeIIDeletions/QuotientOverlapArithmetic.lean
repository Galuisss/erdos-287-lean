import Erdos287.TypeIIDeletions.CrossQuotientArithmetic

namespace Erdos287.TypeIIDeletions

open scoped Classical
open Erdos287.AffineDivisorMean

theorem unit_intCast_mul_modulus_coprime (a : ℤ) (s e : ℕ)
    (hs : IsUnit (a : ZMod s)) (he : e.Coprime a.natAbs) : IsUnit (a : ZMod (s * e)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] at hs ⊢
  exact (hs.symm.mul_right he.symm).symm

theorem quotient_overlap_residue (u n₁ n₂ s e : ℕ) [NeZero (s * e)] (a : ℤ)
    (ha : IsUnit (a : ZMod s)) (he : e.Coprime a.natAbs)
    (h₁ : ((u * n₁ : ℕ) : ZMod s) = (a : ZMod s))
    (h₂ : ((u * n₂ : ℕ) : ZMod s) = (a : ZMod s))
    (he₁ : e ∣ (((u : ℤ) * n₁ - a) / s).natAbs)
    (he₂ : e ∣ (((u : ℤ) * n₂ - a) / s).natAbs) :
    (n₂ : ZMod (s * e)) = (n₁ : ZMod (s * e)) := by
  exact two_progressions_residue u n₁ n₂ (s * e) a
    (unit_intCast_mul_modulus_coprime a s e ha he)
    (quotient_divisor_congruence u n₁ s e a h₁ he₁)
    (quotient_divisor_congruence u n₂ s e a h₂ he₂)

theorem modulus_le_endpoint_of_ne (n₁ n₂ q Z : ℕ) (h₁ : n₁ ≤ Z) (h₂ : n₂ ≤ Z)
    (hne : n₁ ≠ n₂) (hmod : n₁ ≡ n₂ [MOD q]) : q ≤ Z := by
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hh) hmod.dvd').trans ((Nat.sub_le _ _).trans h₂)
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hh) hmod.symm.dvd').trans ((Nat.sub_le _ _).trans h₁)

theorem offdiagonal_residue_card (N Y q n₁ Z : ℕ) [NeZero q]
    (hn₁ : 0 < n₁) (hn₁Z : n₁ ≤ Z) (hZ : N + Y ≤ Z) :
    (((Finset.Ioc N (N + Y)).filter (fun n₂ : ℕ =>
      (n₂ : ZMod q) = (n₁ : ZMod q) ∧ n₂ ≠ n₁)).card : ℝ) ≤ (Z : ℝ) / q := by
  let P := (Finset.Ioc 0 Z).filter (fun n₂ : ℕ => (n₂ : ZMod q) = (n₁ : ZMod q))
  have hm : n₁ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn₁, hn₁Z⟩, rfl⟩
  have hP : P.card ≤ Z / q + 1 := by
    have hh := ProgressionDivisors.progression_divisor_card 0 Z q 1 (n₁ : ZMod q)
    simpa [P] using hh
  have herase : (P.erase n₁).card ≤ Z / q := by
    have hh := Finset.card_erase_add_one hm
    omega
  have hsub : ((Finset.Ioc N (N + Y)).filter (fun n₂ : ℕ =>
      (n₂ : ZMod q) = (n₁ : ZMod q) ∧ n₂ ≠ n₁)) ⊆ P.erase n₁ := by
    intro n₂ hn₂
    have hh := Finset.mem_filter.mp hn₂
    have hi := Finset.mem_Ioc.mp hh.1
    exact Finset.mem_erase.mpr ⟨hh.2.2, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega, hi.2.trans hZ⟩, hh.2.1⟩⟩
  exact (by exact_mod_cast (Finset.card_le_card hsub).trans herase :
    (((Finset.Ioc N (N + Y)).filter (fun n₂ : ℕ =>
      (n₂ : ZMod q) = (n₁ : ZMod q) ∧ n₂ ≠ n₁)).card : ℝ) ≤ (Z / q : ℕ)).trans Nat.cast_div_le

end Erdos287.TypeIIDeletions
