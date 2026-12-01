import Erdos287.RootDistributionReduction.TypeIISharedShort.Edges.Data
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace Erdos287.PairPrimeMoment

inductive SharedTTRegion where
  | aux
  | diagonal
  | gcd
  | rr
  | qr
  | rq
  | retained
  deriving DecidableEq

instance : Fintype SharedTTRegion where
  elems := {.aux, .diagonal, .gcd, .rr, .qr, .rq, .retained}
  complete := by intro x; cases x <;> simp

noncomputable section
open scoped Classical

def typeIISharedTTRegion (Y W : ℝ) (p q : ℕ × ℕ) (m n : ℕ) : SharedTTRegion :=
  if Y < (Nat.gcd p.1 q.1 : ℝ) then .aux else
  if m = n then .diagonal else
  if W < (Nat.gcd m n : ℝ) then .gcd else
  if Y < (Nat.gcd p.2 q.2 : ℝ) then .rr else
  if Y < (Nat.gcd p.1 q.2 : ℝ) then .qr else
  if Y < (Nat.gcd p.2 q.1 : ℝ) then .rq else .retained

def typeIISharedTTRetainedMask (Y W : ℝ) (p q : ℕ × ℕ) (m n : ℕ) : Prop :=
  (Nat.gcd p.1 q.1 : ℝ) ≤ Y ∧ m ≠ n ∧ (Nat.gcd m n : ℝ) ≤ W ∧
    (Nat.gcd p.2 q.2 : ℝ) ≤ Y ∧ (Nat.gcd p.1 q.2 : ℝ) ≤ Y ∧ (Nat.gcd p.2 q.1 : ℝ) ≤ Y

theorem typeIISharedTTRegion_retained_iff (Y W : ℝ) (p q : ℕ × ℕ) (m n : ℕ) :
    typeIISharedTTRegion Y W p q m n = .retained ↔ typeIISharedTTRetainedMask Y W p q m n := by
  unfold typeIISharedTTRegion typeIISharedTTRetainedMask
  split_ifs <;> simp_all

theorem typeIISharedTTRetainedMask_swap (Y W : ℝ) (p q : ℕ × ℕ) (m n : ℕ) :
    typeIISharedTTRetainedMask Y W q p n m ↔ typeIISharedTTRetainedMask Y W p q m n := by
  simp only [typeIISharedTTRetainedMask, Nat.gcd_comm]
  tauto

theorem typeIISharedTTRetainedMask_off {Y W : ℝ} {p q : ℕ × ℕ} {m n : ℕ}
    (h : typeIISharedTTRetainedMask Y W p q m n) : m ≠ n := h.2.1

theorem typeIISharedTTRegion_aux {Y W : ℝ} {p q : ℕ × ℕ} {m n : ℕ}
    (h : typeIISharedTTRegion Y W p q m n = .aux) : Y < (Nat.gcd p.1 q.1 : ℝ) := by
  unfold typeIISharedTTRegion at h
  split_ifs at h <;> simp_all

theorem typeIISharedTTRegion_diagonal {Y W : ℝ} {p q : ℕ × ℕ} {m n : ℕ}
    (h : typeIISharedTTRegion Y W p q m n = .diagonal) : m = n := by
  unfold typeIISharedTTRegion at h
  split_ifs at h <;> simp_all

theorem typeIISharedTTRegion_gcd {Y W : ℝ} {p q : ℕ × ℕ} {m n : ℕ}
    (h : typeIISharedTTRegion Y W p q m n = .gcd) : W < (Nat.gcd m n : ℝ) := by
  unfold typeIISharedTTRegion at h
  split_ifs at h <;> simp_all

theorem typeIISharedTTRegion_rr {Y W : ℝ} {p q : ℕ × ℕ} {m n : ℕ}
    (h : typeIISharedTTRegion Y W p q m n = .rr) : typeIISharedOverlapEdgeMask .rr Y p q m n := by
  unfold typeIISharedTTRegion at h
  split_ifs at h <;> simp_all [typeIISharedOverlapEdgeMask, typeIISharedQuotientOverlapBad]

theorem typeIISharedTTRegion_qr {Y W : ℝ} {p q : ℕ × ℕ} {m n : ℕ}
    (h : typeIISharedTTRegion Y W p q m n = .qr) : typeIISharedOverlapEdgeMask .qr Y p q m n := by
  unfold typeIISharedTTRegion at h
  split_ifs at h <;> simp_all [typeIISharedOverlapEdgeMask]

theorem typeIISharedTTRegion_rq {Y W : ℝ} {p q : ℕ × ℕ} {m n : ℕ}
    (h : typeIISharedTTRegion Y W p q m n = .rq) : typeIISharedOverlapEdgeMask .rq Y p q m n := by
  unfold typeIISharedTTRegion at h
  split_ifs at h <;> simp_all [typeIISharedOverlapEdgeMask]

end
end Erdos287.PairPrimeMoment
