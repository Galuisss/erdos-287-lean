import Erdos287.ClassicalDI.SharedShort.ActualClass
import Erdos287.ClassicalDI.SharedShort.Native.LabelSourceCompletion

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
set_option maxHeartbeats 900000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}

theorem actual_classes_card_bound
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (hsmall : ∀ cl ∈ Native.actualSharedLabelClasses P, (cl.overlap : ℝ) ≤ x ^ IntervalMean.v) :
    ((Native.actualSharedLabelClasses P).card : ℝ) ≤ x ^ (5 * IntervalMean.v) := by
  let B := ⌊x ^ IntervalMean.v⌋₊
  have hP (p : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1)
      (hp : p ∈ P) : Native.actualSharedLabelOverlap p.1 p.2 ≤ B := by
    apply Nat.le_floor
    exact hsmall (Native.actualSharedLabelClass p.1 p.2) (mem_image.mpr ⟨p, hp, rfl⟩)
  have hb : (B : ℝ) ≤ x ^ IntervalMean.v := Nat.floor_le (Real.rpow_nonneg (Threshold.pos_of_quarter_le hx).le _)
  calc
    _ ≤ (B : ℝ) ^ 5 := by exact_mod_cast Native.actualSharedLabelClasses_card_le P B hP
    _ ≤ (x ^ IntervalMean.v) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg B) hb 5
    _ = _ := by
      rw [← Real.rpow_mul_natCast (Threshold.pos_of_quarter_le hx).le]
      congr 1
      ring

/-- Closed class PSD budget for the original completed label source. -/
theorem actual_label_source_bound
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (f : ArithmeticFunction ℂ) (mainBlock S Q V Kt Y : ℕ) (hS : 0 < S) (hV : 0 < V)
    (Qs Ns Hs : Finset ℕ) (hQs : ∀ q ∈ Qs, 0 < q)
    (hNs : Ns ⊆ Ico V (2 * V)) (hHs : Hs ⊆ Icc 1 Y)
    (haux : ∀ p ∈ P, p.1.val.1 ∈ Qs ∧ p.2.val.1 ∈ Qs)
    (hG : ∀ p ∈ P, (Nat.gcd p.1.val.1 p.2.val.1 : ℝ) ≤ overlapCutoff x)
    (Ms Ts : Finset ℕ+) (hMs : ∀ m ∈ Ms, (V : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * V)
    (hTs : ∀ t ∈ Ts, (t : ℕ) ≤ Kt) (dL dR ell : ℕ+)
    (hcap : 4 * ((2 : ℝ) ^ mainBlock / S) * V ≤ N ^ (3 : ℕ))
    (beta : ℕ → ℕ → ℕ → ℕ → ℂ) (mellin phaseLeft phaseRight : ℝ) (frequency : ℤ)
    (geometry : ∀ cl ∈ Native.actualSharedLabelClasses (Native.actualSharedActiveLabelPairs P f mainBlock S),
      ActualClassGeometry A e x mainBlock S Q V Y Kt ell Qs Ns Hs dL dR beta
        mellin phaseLeft phaseRight frequency cl) :
    (∑ p ∈ P, ∑ m ∈ Ms, ∑ t ∈ Ts,
      if Native.actualSharedActiveLabel f mainBlock S p.1 ∧ Native.actualSharedActiveLabel f mainBlock S p.2 then
        (Native.actualSharedLabelSquaredSource Ns Hs p.1 p.2 dL dR m t ell
          (beta p.1.val.1 p.2.val.1 t) mellin phaseLeft phaseRight (frequency * t)).re else 0) ≤
      Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v) *
        typeIISource Q ((2 : ℝ) ^ mainBlock / S) V Kt Y := by
  let P₀ := Native.actualSharedActiveLabelPairs P f mainBlock S
  let C := Native.actualSharedLabelClasses P₀
  let T := typeIISource Q ((2 : ℝ) ^ mainBlock / S) V Kt Y
  have hx0 := Threshold.pos_of_quarter_le hx
  have hCsp := Threshold.spectralConstant_pos
  have hR : 0 ≤ (2 : ℝ) ^ mainBlock / S := by positivity
  have hT : 0 ≤ T := by dsimp only [T]; unfold typeIISource; positivity
  have hcard : (C.card : ℝ) ≤ x ^ (5 * IntervalMean.v) :=
    actual_classes_card_bound hx P₀ (fun cl hcl => (geometry cl hcl).overlap_small)
  have hmass : (∑ cl ∈ C, actualClassSmoothedMass A e
      mainBlock S V Kt ell Qs Ns Hs dL dR beta mellin phaseLeft phaseRight frequency Y (overlapCutoff x) cl) ≤
      (C.card : ℝ) * (2 * Threshold.spectralConstant * x ^ nativePowerLoss * T) := by
    apply (sum_le_sum (fun cl hcl => (geometry cl hcl).mass_bound hx)).trans_eq
    simp only [sum_const, nsmul_eq_mul, T, C, P₀]
  have hb := Native.actualSharedLabelSource_completed_smoothed_M0 hN P f mainBlock S V Kt Y hS hV
    Qs Ns Hs hQs hNs hHs haux (overlapCutoff x) hG Ms Ts hMs hTs dL dR ell hcap
    beta mellin phaseLeft phaseRight frequency
  apply hb.trans
  have hh := mul_le_mul_of_nonneg_left hmass
    (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le DITail.omega)
  apply hh.trans
  have hscale : N ^ DITail.omega ≤ x ^ IntervalMean.v := Real.rpow_le_rpow
    (Threshold.pos_of_quarter_le hN).le hNx (by norm_num [DITail.omega])
  have htwo : (2 : ℝ) ≤ x ^ IntervalMean.v := by
    have hp := regular_polylog_budget_M26 (Threshold.legacy_quarter_le hx) (J := 1) (by norm_num)
    rw [pow_one] at hp
    have hl := Threshold.one_le_log_of_quarter_le hx
    exact (show (2 : ℝ) ≤ 100 * Real.log x by linarith).trans hp
  calc
    _ ≤ x ^ IntervalMean.v * (x ^ (5 * IntervalMean.v) *
        (x ^ IntervalMean.v * Threshold.spectralConstant * x ^ nativePowerLoss * T)) := by
      gcongr
    _ = _ := by
      rw [show nativePowerLoss + 7 * IntervalMean.v =
        IntervalMean.v + (5 * IntervalMean.v + (IntervalMean.v + nativePowerLoss)) by ring]
      simp only [Real.rpow_add hx0]
      ring

end
end Erdos287.ClassicalDI.SharedShort
