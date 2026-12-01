import Erdos287.ClassicalDI.SharedShort.ActualClass
import Erdos287.ClassicalDI.SharedShort.Native.LabelClassData

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Common lengths and supports of an actual completed label box. -/
structure ActualClassWindow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (x : ℝ) (mainBlock S Q V Y Kt ell : ℕ)
    (Qs Ns Hs : Finset ℕ) (dL dR : ℕ) (frequency : ℤ) where
  F_pos : 0 < A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0))
  dL_pos : 0 < dL
  dR_pos : 0 < dR
  ell_pos : 0 < ell
  Q_pos : 0 < Q
  Kt_pos : 0 < Kt
  S_pos : 0 < S
  F_small : (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℕ) ≤ x ^ IntervalMean.v
  dilation_small : ((dL * dR : ℕ) : ℝ) ≤ x ^ IntervalMean.v
  Q_upper : (Q : ℝ) ≤ x ^ (1 / 1000 : ℝ)
  V_lower : x ^ (1 / 25 : ℝ) ≤ (V : ℝ)
  V_upper : (V : ℝ) ≤ x ^ (1 / 3 : ℝ)
  R_lower : x ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ mainBlock / S
  R_upper : (2 : ℝ) ^ mainBlock / S ≤ x ^ (27 / 50 : ℝ)
  Y_upper : (Y : ℝ) ≤ x ^ (3 : ℕ)
  S_upper : (S : ℝ) ≤ x ^ (3 : ℕ)
  QY : (Q : ℝ) ^ 2 ≤ Y
  KtS : (Kt : ℝ) ≤ (V : ℝ) / S
  strong : 1000 * (Q : ℝ) ^ 2 * Y ≤ S
  Qs_window : Qs ⊆ Ico Q (2 * Q)
  Ns_window : Ns ⊆ Ico V (2 * V)
  Hs_window : Hs ⊆ Icc 1 Y
  frequency_ne : frequency ≠ 0
  frequency_abs : (frequency.natAbs : ℝ) ≤
    A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0))

namespace ActualClassWindow
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {x N : ℝ} {Aux WF : Finset ℕ}
  {mainBlock S Q V Y Kt ell : ℕ} {Qs Ns Hs : Finset ℕ} {dL dR : ℕ} {frequency : ℤ}
  (w : ActualClassWindow A e x mainBlock S Q V Y Kt ell Qs Ns Hs dL dR frequency)

/-- The class geometry is constructed from the actual label metadata and the common window. -/
def atClass
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (cl : SharedShortLabelClass) (hcl : cl ∈ Native.actualSharedLabelClasses P)
    (hsmall : (cl.overlap : ℝ) ≤ x ^ IntervalMean.v)
    (beta : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hbeta : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, ∀ t ∈ Icc 1 Kt, ∀ k ∈ Ns, ‖beta q₁ q₂ t k‖ ≤ x ^ IntervalMean.v)
    (mellin phaseLeft phaseRight : ℝ) :
    ActualClassGeometry A e x mainBlock S Q V Y Kt ell Qs Ns Hs dL dR beta
      mellin phaseLeft phaseRight frequency cl := by
  obtain ⟨hg, ha, hb, hr, hs, hadvd, hbdvd⟩ := Native.actualSharedLabelClass_data P cl hcl
  have hmain : cl.mainLeft ≤ cl.overlap ∧ cl.mainRight ≤ cl.overlap := by
    obtain ⟨p, hp, he⟩ := mem_image.mp hcl
    have hc := (mem_sharedShortLabelClassCarrier (Native.actualSharedLabelOverlap p.1 p.2) _).mp
      (Native.actualSharedLabelClass_mem_carrier p.1 p.2 _ le_rfl)
    rw [he] at hc
    have heover : Native.actualSharedLabelOverlap p.1 p.2 = cl.overlap :=
      congrArg SharedShortLabelClass.overlap he
    rw [heover] at hc
    exact ⟨(mem_Icc.mp hc.2.2.2.1).2, (mem_Icc.mp hc.2.2.2.2).2⟩
  let g : SharedShortFrozenFamilyData x := {
    F := A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0))
    cl := cl, dL := dL, dR := dR, ℓ := ell, Q := Q, V := V, Y := Y, Kt := Kt, S := S
    R := (2 : ℝ) ^ mainBlock / S, Qs := Qs, Ns := Ns, Hs := Hs, β := beta
    τ := mellin, x := phaseLeft, y := phaseRight, a := frequency
    F_pos := w.F_pos, overlap_pos := hg, aux_left_pos := ha, aux_right_pos := hb
    main_left_pos := hr, main_right_pos := hs, aux_left_dvd := hadvd, aux_right_dvd := hbdvd
    main_left_le := hmain.1, main_right_le := hmain.2
    dL_pos := w.dL_pos, dR_pos := w.dR_pos, ell_pos := w.ell_pos, Q_pos := w.Q_pos
    Kt_pos := w.Kt_pos, S_pos := w.S_pos
    F_small := w.F_small, overlap_small := hsmall, dilation_small := w.dilation_small
    Q_upper := w.Q_upper, V_lower := w.V_lower, V_upper := w.V_upper
    R_lower := w.R_lower, R_upper := w.R_upper, Y_upper := w.Y_upper, S_upper := w.S_upper
    QY := w.QY, KtS := w.KtS, strong := w.strong
    Qs_window := w.Qs_window, Ns_window := w.Ns_window, Hs_window := w.Hs_window
    β_bound := hbeta, a_ne := w.frequency_ne
    a_abs := by simpa only [Nat.cast_mul] using w.frequency_abs }
  exact {
    data := g, F_eq := rfl, cl_eq := rfl, dL_eq := rfl, dR_eq := rfl, ell_eq := rfl
    Q_eq := rfl, V_eq := rfl, Y_eq := rfl, Kt_eq := rfl, S_eq := rfl, R_eq := rfl
    Qs_eq := rfl, Ns_eq := rfl, Hs_eq := rfl, beta_eq := rfl
    mellin_eq := rfl, phaseLeft_eq := rfl, phaseRight_eq := rfl, frequency_eq := rfl }

end ActualClassWindow
end
end Erdos287.ClassicalDI.SharedShort
