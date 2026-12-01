import Erdos287.ClassicalDI.SharedShort.ClassWindow
import Erdos287.ClassicalDI.SharedShort.Native.RootBoxSourceEnergy
import Erdos287.ClassicalDI.SharedShort.Native.LabelSourceCompletion

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Finite supports, original coefficients, and geometry of one native compatible box. -/
structure BoxData {n : ℕ} (A : IntegerTemplate sieveDimension)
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
  T : ℝ
  Cmin : ℝ
  Cmax : ℝ
  U : ℝ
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
  T_pos : 0 < T
  Cmin_pos : 0 < Cmin
  Cmax_pos : 0 < Cmax
  period_window : ∀ p ∈ Ps,
    Cmin ≤ (d : ℝ) * Native.actualSharedLabelStaticPeriod p.1 p.2 1 ∧
      (d : ℝ) * Native.actualSharedLabelStaticPeriod p.1 p.2 1 ≤ Cmax
  period_ratio : Cmax ≤ 16 * Cmin
  t_window : ∀ t ∈ Ts, T ≤ |(t : ℝ)| ∧ |(t : ℝ)| ≤ 2 * T
  U_nonneg : 0 ≤ U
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

namespace BoxData
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S : ℕ}
  {β : ℕ → ℂ} {d : ℕ} {dL dR ell : ℕ+} {sign : ℤ}

/-- The source is always the full original-root native kernel sum. -/
def source (B : BoxData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign)
    (f : ArithmeticFunction ℂ) (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) : ℂ :=
  ∑ p ∈ B.Ps, ∑ m ∈ B.Ms, ∑ t ∈ B.Ts, B.row p m t *
    ∑ a, ∑ b, Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β B.Ns B.Hs
      ⟨p.1, a⟩ ⟨p.2, b⟩ d dL dR m t ell sign DICutoff.order r B.M
        (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) B.U hw hL hR

/-- Common-window metadata constructs each actual label-class geometry. -/
def geometry (B : BoxData A e N x Aux WF hN auxBlock mainBlock S β d dL dR ell sign)
    (f : ArithmeticFunction ℂ) (cl : SharedShortLabelClass)
    (hcl : cl ∈ Native.actualSharedLabelClasses (Native.actualSharedActiveLabelPairs B.Ps f mainBlock S)) :
    ActualClassGeometry A e x mainBlock S B.Q B.V B.Y B.Kt ell B.Qs B.Ns B.Hs dL dR
      (fun _ _ _ _ => 0) 0 0 0 (sign * Native.actualSharedIntegerMain A e) cl := by
  apply B.window.atClass (Native.actualSharedActiveLabelPairs B.Ps f mainBlock S) cl hcl
  · obtain ⟨p, hp, he⟩ := mem_image.mp hcl
    have hp' : p ∈ B.Ps := (mem_filter.mp hp).1
    have hh := B.class_overlap p hp'
    have hov : Native.actualSharedLabelOverlap p.1 p.2 = cl.overlap :=
      congrArg SharedShortLabelClass.overlap he
    rwa [hov] at hh
  · intro q₁ hq₁ q₂ hq₂ t ht k hk
    simp only [norm_zero]
    exact Real.rpow_nonneg B.x_nonneg _

end BoxData
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
