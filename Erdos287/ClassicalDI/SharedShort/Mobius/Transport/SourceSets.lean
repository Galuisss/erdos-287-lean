import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.RootBoxes
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.FiniteSource
import Erdos287.ClassicalDI.SharedShort.RetainedGeometry

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}

/-- The four genuine label-overlap gates of the retained root family. -/
def retainedLabels (x : ℝ) (p q : ℕ × ℕ) : Prop :=
  (Nat.gcd p.1 q.1 : ℝ) ≤ overlapCutoff x ∧
  (Nat.gcd p.2 q.2 : ℝ) ≤ overlapCutoff x ∧
  (Nat.gcd p.1 q.2 : ℝ) ≤ overlapCutoff x ∧
  (Nat.gcd p.2 q.1 : ℝ) ≤ overlapCutoff x

def cutoffBound (x : ℝ) : ℕ := ⌈Deletion.shortGcdCutoff x⌉₊
def gcdBound (x : ℝ) : ℕ := ⌊Deletion.shortGcdCutoff x⌋₊

theorem retained_ordered_iff (x : ℝ) (p q : ℕ × ℕ) (m k : ℕ) :
    typeIISharedTTRetainedMask (overlapCutoff x) (Deletion.shortGcdCutoff x) p q m k ∧ k < m ↔
      Nat.gcd m k ≤ gcdBound x ∧ k < m ∧ retainedLabels x p q := by
  have hW : 0 ≤ Deletion.shortGcdCutoff x := by unfold Deletion.shortGcdCutoff; positivity
  unfold typeIISharedTTRetainedMask retainedLabels gcdBound
  constructor
  · rintro ⟨⟨hqq, hoff, hgcd, hrr, hqr, hrq⟩, hkm⟩
    exact ⟨Nat.le_floor hgcd, hkm, hqq, hrr, hqr, hrq⟩
  · rintro ⟨hgcd, hkm, hqq, hrr, hqr, hrq⟩
    have hg : (Nat.gcd m k : ℝ) ≤ Deletion.shortGcdCutoff x :=
      (show (Nat.gcd m k : ℝ) ≤ ⌊Deletion.shortGcdCutoff x⌋₊ by exact_mod_cast hgcd).trans (Nat.floor_le hW)
    exact ⟨⟨hqq, hkm.ne', hg, hrr, hqr, hrq⟩, hkm⟩

/-- The actual finite label-pair support, including the original Möbius divisor condition. -/
def cutoffLabelPairs (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (x : ℝ) (ell : ℕ) :
    Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) :=
  (supportedLabelPairs hN auxBlock mainBlock S).filter
    (fun p => labelGate (retainedLabels x) ell p.1.val p.2.val)

def reducedAnnulus (V d : ℕ) : Finset ℕ :=
  Ico (sharedCommonReducedScale V d) (2 * sharedCommonReducedScale V d)

def reducedRows (V d : ℕ) : Finset ℕ+ :=
  (sharedCommonReducedCarrier (Ico V (2 * V)) d).subtype (0 < ·)

def gapRows (V d S : ℕ) : Finset ℕ+ :=
  (Icc 1 (sharedCommonReducedScale V d / S)).subtype (0 < ·)

def splitSelector (d dL : ℕ) (m : ℕ+) : ℂ :=
  if dL = sharedCommonLeft d m then 1 else 0

theorem splitSelector_norm (d dL : ℕ) (m : ℕ+) : ‖splitSelector d dL m‖ ≤ 1 := by
  unfold splitSelector
  split_ifs <;> norm_num

theorem moebius_norm_le (ell : ℕ) : ‖(ArithmeticFunction.moebius ell : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := ell)

theorem cutoffLabelPairs_overlap
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S ell : ℕ)
    (p) (hp : p ∈ cutoffLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN auxBlock mainBlock S x ell) :
    (Native.actualSharedLabelOverlap p.1 p.2 : ℝ) ≤ x ^ IntervalMean.v := by
  have hr := (mem_filter.mp hp).2.1
  have hh := Native.actualSharedLabelOverlap_four_bound p.1 p.2
    (show 0 ≤ overlapCutoff x by unfold overlapCutoff; positivity) hr.1 hr.2.2.1 hr.2.2.2 hr.2.1
  exact hh.trans (overlapCutoff_power_M0 hx 4 (by norm_num))

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
