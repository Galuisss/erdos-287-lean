import Erdos287.Kloosterman.Completion
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.NumberTheory.Divisors

/-! Signed inverse representatives and the actual divisor fibre in the interval initial estimate. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

def inversePair {q : ℕ} (u : (ZMod q)ˣ) : ℤ × ℤ :=
  ((u : ZMod q).valMinAbs, ((u⁻¹ : (ZMod q)ˣ) : ZMod q).valMinAbs)

theorem inversePair_injective (q : ℕ) : Function.Injective (@inversePair q) := by
  intro u v huv
  apply Units.ext
  have h := congrArg Prod.fst huv
  exact ZMod.injective_valMinAbs h

theorem inversePair_dvd {q : ℕ} (u : (ZMod q)ˣ) :
    (q : ℤ) ∣ (inversePair u).1 * (inversePair u).2 - 1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [Int.cast_sub, Int.cast_mul, inversePair, ZMod.coe_valMinAbs,
    Units.val_inv_eq_inv_val, Units.mul_inv, Int.cast_one, sub_self]

theorem inversePair_nonzero {q : ℕ} (hq : 1 < q) (u : (ZMod q)ˣ) :
    (inversePair u).1 ≠ 0 ∧ (inversePair u).2 ≠ 0 := by
  letI : Fact (1 < q) := ⟨hq⟩
  constructor
  · exact (ZMod.valMinAbs_eq_zero _).not.mpr (Units.ne_zero u)
  · exact (ZMod.valMinAbs_eq_zero _).not.mpr (Units.ne_zero (u⁻¹))

theorem inversePair_abs_le {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    (inversePair u).1.natAbs ≤ q / 2 ∧ (inversePair u).2.natAbs ≤ q / 2 :=
  ⟨ZMod.natAbs_valMinAbs_le _, ZMod.natAbs_valMinAbs_le _⟩

theorem inversePair_product_one {q : ℕ} (u : (ZMod q)ˣ)
    (h : (inversePair u).1 * (inversePair u).2 = 1) :
    inversePair u = (1, 1) ∨ inversePair u = (-1, -1) := by
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with h | h
  · exact Or.inl (Prod.ext h.1 h.2)
  · exact Or.inr (Prod.ext h.1 h.2)

theorem inversePair_product_one_card_le (q : ℕ) [NeZero q] :
    ((univ : Finset (ZMod q)ˣ).filter
      (fun u => (inversePair u).1 * (inversePair u).2 = 1)).card ≤ 2 := by
  classical
  let S := (univ : Finset (ZMod q)ˣ).filter (fun u => (inversePair u).1 * (inversePair u).2 = 1)
  have hs : S.image inversePair ⊆ {(1, 1), (-1, -1)} := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    rcases inversePair_product_one u (mem_filter.mp hu).2 with h | h <;> simp [h]
  calc
    S.card = (S.image inversePair).card := (card_image_of_injective S (inversePair_injective q)).symm
    _ ≤ ({(1, 1), (-1, -1)} : Finset (ℤ × ℤ)).card := card_le_card hs
    _ ≤ 2 := by simp

theorem modulus_mem_inverse_divisors {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hne : a * b ≠ 1) (hdiv : (q : ℤ) ∣ a * b - 1) :
    q ∈ (a * b - 1).natAbs.divisors := by
  apply Nat.mem_divisors.mpr
  refine ⟨?_, ?_⟩
  · exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv)
  · intro hz
    have hzero : a * b - 1 = 0 := Int.natAbs_eq_zero.mp hz
    exact hne (by linarith)

theorem inverse_moduli_card_le (S : Finset ℕ) {a b : ℤ} (hne : a * b ≠ 1)
    (hpos : ∀ q ∈ S, 0 < q) (hdiv : ∀ q ∈ S, (q : ℤ) ∣ a * b - 1) :
    S.card ≤ (a * b - 1).natAbs.divisors.card :=
  card_le_card (fun q hq => modulus_mem_inverse_divisors (hpos q hq) hne (hdiv q hq))

end
end Erdos287.ClassicalDI.IntervalMean
