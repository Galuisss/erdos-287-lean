import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.BoxData
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.CanonicalRows
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.FinitePartition
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.LabelGeometry
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.FiniteCost

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Geometry and original coefficients before splitting the actual period and t annuli. -/
structure SupportData {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N x : ℝ) (Aux WF : Finset ℕ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (β : ℕ → ℂ) (d : ℕ) (dL dR ell : ℕ+) (sign : ℤ) where
  x_nonneg : 0 ≤ x
  Ns : Finset ℕ
  Hs : Finset ℕ
  Qs : Finset ℕ
  Ps : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1)
  Ms : Finset ℕ+
  Ts : Finset ℕ+
  Q : ℕ
  V : ℕ
  Y : ℕ
  Kt : ℕ
  qF : ℕ
  M : ℝ
  Jmax : ℝ
  row : (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) → ℕ+ → ℕ+ → ℂ
  d_pos : 0 < d
  split : dL.val * dR.val = d
  qF_pos : 0 < qF
  fourier_support : ∀ k ∈ Ns, k < qF
  aux_support : ∀ p ∈ Ps,
    p.1.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock ∧
    p.2.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock
  M_pos : 0 < M
  Jmax_nonneg : 0 ≤ Jmax
  coefficient_norm : ∀ m, ‖β (d * m)‖ ≤ x ^ IntervalMean.v
  row_norm : ∀ p ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖row p m t‖ ≤ 1
  expanded_period : ∀ p ∈ Ps,
    (Native.actualSharedLabelExpandedClassPeriod p.1 p.2 dL dR : ℝ) ≤ Jmax
  window : ActualClassWindow A e x mainBlock S Q V Y Kt ell Qs Ns Hs dL dR
    (sign * Native.actualSharedIntegerMain A e)
  V_pos : 0 < V
  aux_window : ∀ p ∈ Ps, p.1.val.1 ∈ Qs ∧ p.2.val.1 ∈ Qs
  aux_overlap : ∀ p ∈ Ps, (Nat.gcd p.1.val.1 p.2.val.1 : ℝ) ≤ overlapCutoff x
  class_overlap : ∀ p ∈ Ps, (Native.actualSharedLabelOverlap p.1 p.2 : ℝ) ≤ x ^ IntervalMean.v
  m_window : ∀ m ∈ Ms, (V : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * V
  t_cap : ∀ t ∈ Ts, (t : ℕ) ≤ Kt
  main_cap : 4 * ((2 : ℝ) ^ mainBlock / S) * V ≤ N ^ (3 : ℕ)

namespace SupportData
attribute [local irreducible] Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  Dispersion.actualDensityWeight actualPairCarrierRootWeight DICutoff.order
  Native.actualSharedFixedModulus Native.actualSharedBaseModulus Native.actualSharedPrimitive
  Native.actualSharedAuxPrimitive Native.actualSharedLongPrimitive
  Native.actualSharedStaticCommonExpression Native.actualSharedFrozenCommonExpression
attribute [local irreducible] Native.actualSharedStaticRawCommonFrequencyKernel
  Native.actualSharedCanonicalCommonProfileKernel Native.actualSharedFrozenCommonProfileKernel
  Native.actualSharedStaticPeriod Native.actualSharedPairCarrier Native.actualSharedBeyondBVKernelRow
  pairProductSchwartz naturalKernelRow
set_option maxHeartbeats 800000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S : ℕ}
  {β : ℕ → ℂ} {d : ℕ} {dL dR ell : ℕ+} {sign : ℤ}

 def periodIndex (B : SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign)
    (p : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) : ℕ :=
  Nat.log 2 (Native.actualSharedLabelStaticPeriod p.1 p.2 1)

 def profileUpper (B : SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign) (c : ℕ) : ℝ :=
  6 * B.M / ((2 : ℝ) ^ c * S)

/-- The common period cell upper endpoint covers the original profile integration support. -/
theorem profileUpper_valid
    (B : SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) :
    6 * B.M / ((Native.actualSharedStaticPeriod i z 1 : ℝ) * S) ≤
      B.profileUpper (B.periodIndex (i.1, z.1)) := by
  have hC : 0 < Native.actualSharedLabelStaticPeriod i.1 z.1 1 := labelStaticPeriod_pos i.1 z.1
  have hlo : (2 : ℝ) ^ B.periodIndex (i.1, z.1) ≤
      (Native.actualSharedLabelStaticPeriod i.1 z.1 1 : ℝ) := by
    have he := Nat.pow_log_le_self 2 hC.ne'
    exact_mod_cast he
  have hS : (0 : ℝ) < S := by exact_mod_cast B.window.S_pos
  have hM := B.M_pos
  have hCR : (0 : ℝ) < Native.actualSharedLabelStaticPeriod i.1 z.1 1 := by exact_mod_cast hC
  unfold profileUpper
  rw [Native.actualSharedStaticPeriod_eq_label]
  apply (div_le_div_iff₀ (mul_pos hCR hS) (mul_pos (by positivity) hS)).mpr
  have hh := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 6 * B.M * S by positivity)
  nlinarith only [hh]

def cellCount (B : SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign) : ℕ :=
  (B.Ps.image B.periodIndex).card * (B.Ts.image (fun t : ℕ+ => Nat.log 2 (t : ℕ))).card

/-- The two finite partitions are counted from their actual original period and t supports. -/
theorem cellCount_le
    (B : SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign)
    (hperiod : ∀ p ∈ B.Ps, (d * Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℕ) ≤ x ^ (3 : ℕ))
    (ht : ∀ t ∈ B.Ts, (t : ℝ) ≤ x ^ (3 : ℕ)) :
    (B.cellCount : ℝ) ≤ (FactorableUpper.dyadicCount (x ^ (3 : ℕ)) : ℝ) ^ 2 := by
  have hc : (B.Ps.image B.periodIndex).card ≤ FactorableUpper.dyadicCount (x ^ (3 : ℕ)) := by
    apply (card_le_card (t := range (FactorableUpper.dyadicCount (x ^ (3 : ℕ)))) ?_).trans_eq (card_range _)
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
    have hle : Native.actualSharedLabelStaticPeriod p.1 p.2 1 ≤
        d * Native.actualSharedLabelStaticPeriod p.1 p.2 1 :=
      Nat.le_mul_of_pos_left _ B.d_pos
    exact mem_range.mpr (FactorableUpper.dyadicIndex_lt_count
      ((show (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) ≤
        (d * Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℕ) by exact_mod_cast hle).trans (hperiod p hp)))
  have hj : (B.Ts.image (fun t : ℕ+ => Nat.log 2 (t : ℕ))).card ≤ FactorableUpper.dyadicCount (x ^ (3 : ℕ)) := by
    apply (card_le_card (t := range (FactorableUpper.dyadicCount (x ^ (3 : ℕ)))) ?_).trans_eq (card_range _)
    intro j hj
    obtain ⟨t, ht', rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (FactorableUpper.dyadicIndex_lt_count (ht t ht'))
  unfold cellCount
  rw [pow_two]
  exact_mod_cast (Nat.mul_le_mul hc hj)

/-- Actual finite dyadic cells with the same original β, row weights, and static periods. -/
def cell (B : SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign) (c j : ℕ) :
    BoxData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign where
  x_nonneg := B.x_nonneg
  Ns := B.Ns
  Hs := B.Hs
  Qs := B.Qs
  Ps := B.Ps.filter (fun p => B.periodIndex p = c)
  Ms := B.Ms
  Ts := B.Ts.filter (fun t : ℕ+ => Nat.log 2 (t : ℕ) = j)
  Q := B.Q
  V := B.V
  Y := B.Y
  Kt := B.Kt
  qF := B.qF
  M := B.M
  T := (2 : ℝ) ^ j
  Cmin := (d : ℝ) * (2 : ℝ) ^ c
  Cmax := (d : ℝ) * (2 : ℝ) ^ (c + 1)
  U := B.profileUpper c
  Jmax := B.Jmax
  row := B.row
  d_pos := B.d_pos
  split := B.split
  qF_pos := B.qF_pos
  fourier_support := B.fourier_support
  aux_support := fun p hp => B.aux_support p (mem_filter.mp hp).1
  M_pos := B.M_pos
  T_pos := by positivity
  Cmin_pos := by
    have hd : (0 : ℝ) < d := by exact_mod_cast B.d_pos
    positivity
  Cmax_pos := by
    have hd : (0 : ℝ) < d := by exact_mod_cast B.d_pos
    positivity
  period_window := by
    intro p hp
    have he := dyadic_period_window B.Ps
      (fun p => Native.actualSharedLabelStaticPeriod p.1 p.2 1) c
      (fun p _ => labelStaticPeriod_pos p.1 p.2) p hp
    have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    exact ⟨mul_le_mul_of_nonneg_left he.1 hdR, by
      have hh := mul_le_mul_of_nonneg_left he.2 hdR
      simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hh⟩
  period_ratio := by
    rw [pow_succ]
    have hp : (0 : ℝ) ≤ (d : ℝ) * 2 ^ c := by positivity
    nlinarith
  t_window := dyadic_t_window B.Ts j
  U_nonneg := by
    have hM := B.M_pos
    unfold profileUpper
    positivity
  Jmax_nonneg := B.Jmax_nonneg
  coefficient_norm := B.coefficient_norm
  row_norm := fun p hp m hm t ht => B.row_norm p (mem_filter.mp hp).1 m hm t (mem_filter.mp ht).1
  expanded_period := fun p hp => B.expanded_period p (mem_filter.mp hp).1
  window := B.window
  V_pos := B.V_pos
  aux_window := fun p hp => B.aux_window p (mem_filter.mp hp).1
  aux_overlap := fun p hp => B.aux_overlap p (mem_filter.mp hp).1
  class_overlap := fun p hp => B.class_overlap p (mem_filter.mp hp).1
  m_window := B.m_window
  t_cap := fun t ht => B.t_cap t (mem_filter.mp ht).1
  main_cap := B.main_cap

/-- Period and positive-gap partition of the literal original-root native row source. -/
theorem source_eq_cells
    (B : SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign)
    (f : ArithmeticFunction ℂ) (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    (∑ p ∈ B.Ps, ∑ m ∈ B.Ms, ∑ t ∈ B.Ts, B.row p m t *
      ∑ a, ∑ b, Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β B.Ns B.Hs
        ⟨p.1, a⟩ ⟨p.2, b⟩ d dL dR m t ell sign DICutoff.order r B.M
          (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) (B.profileUpper (B.periodIndex p)) hw hL hR) =
      ∑ c ∈ B.Ps.image B.periodIndex,
        ∑ j ∈ B.Ts.image (fun t : ℕ+ => Nat.log 2 (t : ℕ)), (B.cell c j).source f r hw hL hR := by
  rw [finite_box_partition B.Ps B.Ms B.Ts B.periodIndex (fun t : ℕ+ => Nat.log 2 (t : ℕ))]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro j hj
  unfold BoxData.source cell
  dsimp only
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

/-- The original-root source with the period cell's natural common integration upper bound. -/
def unpartitionedSource
    (B : SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign)
    (f : ArithmeticFunction ℂ) (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) : ℂ :=
  ∑ p ∈ B.Ps, ∑ m ∈ B.Ms, ∑ t ∈ B.Ts, B.row p m t *
    ∑ a, ∑ b, Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β B.Ns B.Hs
      ⟨p.1, a⟩ ⟨p.2, b⟩ d dL dR m t ell sign DICutoff.order r B.M
        (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) (B.profileUpper (B.periodIndex p)) hw hL hR

theorem unpartitionedSource_eq_cells
    (B : SupportData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign)
    (f : ArithmeticFunction ℂ) (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    B.unpartitionedSource f r hw hL hR =
      ∑ c ∈ B.Ps.image B.periodIndex,
        ∑ j ∈ B.Ts.image (fun t : ℕ+ => Nat.log 2 (t : ℕ)), (B.cell c j).source f r hw hL hR :=
  B.source_eq_cells f r hw hL hR

end SupportData
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
