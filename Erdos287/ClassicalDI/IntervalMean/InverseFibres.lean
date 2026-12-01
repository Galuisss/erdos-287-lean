import Erdos287.ClassicalDI.IntervalMean.InverseRepresentatives

/-! The level-modulus fibre over a fixed signed inverse pair. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset
open scoped Classical

def modulusUnits (q : ℕ+) : Finset (ZMod (q : ℕ))ˣ := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  exact univ

def inverseIndices (S : Finset ℕ+) : Finset (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) :=
  S.sigma modulusUnits

def inverseFibre (S : Finset ℕ+) (p : ℤ × ℤ) : Finset (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) :=
  (inverseIndices S).filter (fun x => inversePair x.2 = p)

theorem inverseFibre_card_le (S : Finset ℕ+) (p : ℤ × ℤ) (hp : p.1 * p.2 ≠ 1) :
    (inverseFibre S p).card ≤ (p.1 * p.2 - 1).natAbs.divisors.card := by
  apply card_le_card_of_injOn (fun x => (x.1 : ℕ))
  · intro x hx
    have he := (mem_filter.mp hx).2
    apply modulus_mem_inverse_divisors x.1.pos hp
    simpa only [he] using inversePair_dvd x.2
  · intro x hx y hy hxy
    obtain ⟨q, u⟩ := x
    obtain ⟨r, v⟩ := y
    have hqr : q = r := PNat.coe_injective hxy
    subst r
    have hu := (mem_filter.mp hx).2
    have hv := (mem_filter.mp hy).2
    have huv : u = v := inversePair_injective (q : ℕ) (hu.trans hv.symm)
    subst v
    rfl

def signedShell (A : ℕ) : Finset ℤ :=
  (Ico (-(2 * (A : ℤ))) (2 * (A : ℤ))).filter
    (fun x => A ≤ x.natAbs ∧ x.natAbs < 2 * A)

theorem signedShell_card_le (A : ℕ) : (signedShell A).card ≤ 4 * A := by
  apply (card_filter_le _ _).trans
  rw [Int.card_Ico]
  omega

theorem signedShell_pair_card_le (A B : ℕ) :
    ((signedShell A) ×ˢ (signedShell B)).card ≤ 16 * A * B := by
  rw [card_product]
  have h := Nat.mul_le_mul (signedShell_card_le A) (signedShell_card_le B)
  convert h using 1 <;> ring

end
end Erdos287.ClassicalDI.IntervalMean
