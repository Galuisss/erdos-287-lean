module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

def typeIISharedClip (q : ℕ) (A : ℤ) : ℕ := (max 0 (min (q : ℤ) A)).toNat

theorem typeIISharedClip_le (q : ℕ) (A : ℤ) : typeIISharedClip q A ≤ q := by
  unfold typeIISharedClip
  omega

theorem typeIISharedClip_le_iff {q n : ℕ} (hn : n < q) (A : ℤ) :
    typeIISharedClip q A ≤ n ↔ A ≤ (n : ℤ) := by
  unfold typeIISharedClip
  omega

theorem typeIISharedClip_lt_iff {q n : ℕ} (hn : n < q) (B : ℤ) :
    n < typeIISharedClip q B ↔ (n : ℤ) < B := by
  have hh := typeIISharedClip_le_iff hn B
  omega

theorem typeIISharedClip_interval {q n : ℕ} (hn : n < q) (A B : ℤ) :
    (A ≤ (n : ℤ) ∧ (n : ℤ) < B) ↔ typeIISharedClip q A ≤ n ∧ n < typeIISharedClip q B := by
  rw [typeIISharedClip_le_iff hn A, typeIISharedClip_lt_iff hn B]

theorem typeIISharedClip_length (q : ℕ) (A B : ℤ) :
    typeIISharedClip q A + (typeIISharedClip q B - typeIISharedClip q A) ≤ q := by
  have hA := typeIISharedClip_le q A
  have hB := typeIISharedClip_le q B
  omega

end Erdos287.PairPrimeMoment
