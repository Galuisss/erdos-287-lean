import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.SourceSets
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.Cells
import Erdos287.ClassicalDI.SharedShort.FourierModulus

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def signedUnit (negative : Bool) : ℤ := if negative then -1 else 1

def rightDivisor (d : ℕ) (dL : ℕ+) : ℕ+ := (d / dL).toPNat'

theorem rightDivisor_coe (d : ℕ) (dL : ℕ+) (hd : 0 < d) (hdL : (dL : ℕ) ∈ d.divisors) :
    (rightDivisor d dL : ℕ) = d / dL := by
  exact PNat.toPNat'_coe (Nat.div_pos (Nat.le_of_dvd hd (Nat.mem_divisors.mp hdL).1) dL.pos)

def expandedCap {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (x : ℝ) (auxBlock : ℕ) : ℝ :=
  x ^ (5 * IntervalMean.v) *
    (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℕ) *
      ((2 : ℝ) ^ auxBlock) ^ 2

/-- Original raw parameters with finite support, coefficient norm, and actual node geometry. -/
structure Context {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N x M : ℝ) (Aux WF : Finset ℕ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S V H Y : ℕ) (β : ℕ → ℂ) where
  hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x
  N_le_x : N ≤ x
  template_bound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)
  M_pos : 0 < M
  M_lower : N ^ (2 / 3 : ℝ) / 10 ≤ M
  S_pos : 0 < S
  V_pos : 0 < V
  coefficient_norm : ∀ m, ‖β m‖ ≤ x ^ IntervalMean.v
  coefficient_support : ∀ m, m ∉ Ico V (2 * V) → β m = 0
  node_fourier : ∀ d ∈ Icc 1 (gcdBound x), ∀ k ∈ reducedAnnulus V d, k < firstCompletionModulus x
  node_main_cap : ∀ d ∈ Icc 1 (gcdBound x),
    4 * ((2 : ℝ) ^ mainBlock / S) * sharedCommonReducedScale V d ≤ N ^ (3 : ℕ)
  period_cube : ∀ d ∈ Icc 1 (gcdBound x), ∀ ell ∈ Icc 1 (cutoffBound x * cutoffBound x),
    ∀ p ∈ cutoffLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN auxBlock mainBlock S x ell,
      (d * Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℕ) ≤ x ^ (3 : ℕ)
  expanded_period : ∀ d ∈ Icc 1 (gcdBound x), ∀ dL : ℕ+, (dL : ℕ) ∈ d.divisors →
    ∀ ell ∈ Icc 1 (cutoffBound x * cutoffBound x),
      ∀ p ∈ cutoffLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN auxBlock mainBlock S x ell,
        (Native.actualSharedLabelExpandedClassPeriod p.1 p.2 dL (rightDivisor d dL) : ℝ) ≤ expandedCap A e x auxBlock
  window : ∀ d ∈ Icc 1 (gcdBound x), ∀ dL : ℕ+, (dL : ℕ) ∈ d.divisors →
    ∀ ell : ℕ+, (ell : ℕ) ∈ Icc 1 (cutoffBound x * cutoffBound x) → ∀ negative : Bool,
      ActualClassWindow A e x mainBlock S (2 ^ auxBlock) (sharedCommonReducedScale V d) Y
        (sharedCommonReducedScale V d / S) ell
        (Ico (2 ^ auxBlock) (2 * 2 ^ auxBlock))
        (reducedAnnulus V d) (Icc 1 H) dL (rightDivisor d dL)
        (signedUnit negative * Native.actualSharedIntegerMain A e)

namespace Context
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x M : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S V H Y : ℕ} {β : ℕ → ℂ}

/-- The finite source is fixed by the original raw parameters. -/
def source (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β)
    (f : ArithmeticFunction ℂ) (r : ℕ) (w L R : ℝ) : ℂ :=
  finiteCutoffOrderedSource (A := A) (e := e) (Aux := Aux) (WF := WF) hN auxBlock mainBlock S f (Ico V (2 * V)) β
    (cutoffBound x) (gcdBound x) (retainedLabels x) DICutoff.order r g.M_pos w L R H

def upper (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β)
    (p : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) : ℝ :=
  6 * M / ((2 : ℝ) ^ Nat.log 2 (Native.actualSharedLabelStaticPeriod p.1 p.2 1) * S)

theorem upper_valid (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) :
    6 * M / ((Native.actualSharedStaticPeriod i z 1 : ℝ) * S) ≤ g.upper (i.1, z.1) := by
  have hC := labelStaticPeriod_pos i.1 z.1
  have hlo : (2 : ℝ) ^ Nat.log 2 (Native.actualSharedLabelStaticPeriod i.1 z.1 1) ≤
      (Native.actualSharedLabelStaticPeriod i.1 z.1 1 : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hC.ne'
  have hS : (0 : ℝ) < S := by exact_mod_cast g.S_pos
  have hCR : (0 : ℝ) < Native.actualSharedLabelStaticPeriod i.1 z.1 1 := by exact_mod_cast hC
  unfold upper
  rw [Native.actualSharedStaticPeriod_eq_label]
  apply (div_le_div_iff₀ (mul_pos hCR hS) (mul_pos (by positivity) hS)).mpr
  have hh := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 6 * M * S by have := g.M_pos; positivity)
  nlinarith only [hh]

/-- The actual data before period/t partition; every carrier and scalar is fixed above. -/
def supportData (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β)
    (d : ℕ) (hd : d ∈ Icc 1 (gcdBound x)) (dL ell : ℕ+)
    (hdL : (dL : ℕ) ∈ d.divisors) (hell : (ell : ℕ) ∈ Icc 1 (cutoffBound x * cutoffBound x))
    (negative : Bool) :
    SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL (rightDivisor d dL) ell (signedUnit negative) where
  x_nonneg := (Threshold.pos_of_quarter_le g.hx).le
  Ns := reducedAnnulus V d
  Hs := Icc 1 H
  Qs := Ico (2 ^ auxBlock) (2 * 2 ^ auxBlock)
  Ps := cutoffLabelPairs hN auxBlock mainBlock S x ell
  Ms := reducedRows V d
  Ts := gapRows V d S
  Q := 2 ^ auxBlock
  V := sharedCommonReducedScale V d
  Y := Y
  Kt := sharedCommonReducedScale V d / S
  qF := firstCompletionModulus x
  M := M
  Jmax := expandedCap A e x auxBlock
  row := fun _ m _ => splitSelector d dL m
  d_pos := (mem_Icc.mp hd).1
  split := by
    rw [rightDivisor_coe d dL (mem_Icc.mp hd).1 hdL]
    exact Nat.mul_div_cancel' (Nat.mem_divisors.mp hdL).1
  qF_pos := NeZero.pos (firstCompletionModulus x)
  fourier_support := g.node_fourier d hd
  aux_support := by
    intro p hp
    have hh := (mem_filter.mp (mem_filter.mp hp).1).2
    exact ⟨hh.1.1, hh.2.1⟩
  M_pos := g.M_pos
  Jmax_nonneg := by
    have hx0 := Threshold.pos_of_quarter_le g.hx
    unfold expandedCap
    positivity
  coefficient_norm := fun m => g.coefficient_norm (d * m)
  row_norm := fun _ _ m _ _ _ => splitSelector_norm d dL m
  expanded_period := g.expanded_period d hd dL hdL ell hell
  window := g.window d hd dL hdL ell hell negative
  V_pos := sharedCommonReducedScale_pos V d g.V_pos (mem_Icc.mp hd).1
  aux_window := by
    intro p hp
    have hh := (mem_filter.mp (mem_filter.mp hp).1).2
    exact ⟨labelSupport_aux_interval hN auxBlock mainBlock S p.1 hh.1,
      labelSupport_aux_interval hN auxBlock mainBlock S p.2 hh.2⟩
  aux_overlap := by
    intro p hp
    exact (mem_filter.mp hp).2.1.1
  class_overlap := fun p hp => cutoffLabelPairs_overlap g.hx hN auxBlock mainBlock S ell p hp
  m_window := by
    intro m hm
    have hm' : (m : ℕ) ∈ sharedCommonReducedCarrier (Ico V (2 * V)) d := mem_subtype.mp hm
    have hh := mem_Ico.mp (sharedCommonReducedCarrier_dyadic (Ico V (2 * V)) V d
      (mem_Icc.mp hd).1 (Subset.refl _) hm')
    exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2.le⟩
  t_cap := by
    intro t ht
    exact (mem_Icc.mp (mem_subtype.mp ht)).2
  main_cap := g.node_main_cap d hd

end Context
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
