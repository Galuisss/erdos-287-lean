import Erdos287.ClassicalDI.SharedShort.LabelBudget
import Erdos287.ClassicalDI.SharedShort.Native.RootBoxSourceEnergy

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open PairPrimeMoment Finset
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}

/-- The literal full-root compatible box consumes the closed class PSD estimate. -/
theorem actual_root_box_bound_M0
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hNx : N ≤ x)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N)
    (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (hNs : ∀ k ∈ Ns, k < qF)
    (Ps : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (hPs : ∀ p ∈ Ps,
      p.1.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock ∧
      p.2.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (Ms Ts : Finset ℕ+) (d : ℕ) (dL dR ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S) (sign : ℤ) (r : ℕ)
    {M T Cmin Cmax w L R : ℝ}
    (Cs : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1 → ℝ)
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hCs : ∀ p ∈ Ps, Cmin ≤ (d : ℝ) * Cs p ∧ (d : ℝ) * Cs p ≤ Cmax)
    (hts : ∀ t ∈ Ts, T ≤ |(t : ℝ)| ∧ |(t : ℝ)| ≤ 2 * T)
    (U : ℝ) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (row : (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) → ℕ+ → ℕ+ → ℂ)
    (hrow : ∀ l ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖row l m t‖ ≤ 1)
    (hCmax : 0 < Cmax) (hratio : Cmax ≤ 16 * Cmin) (hU : 0 ≤ U)
    {Jmax : ℝ} (hJmax : 0 ≤ Jmax)
    (hβ : ∀ m, ‖β (d * m)‖ ≤ x ^ IntervalMean.v)
    (hJ : ∀ l ∈ Ps, (Native.actualSharedLabelExpandedClassPeriod l.1 l.2 dL dR : ℝ) ≤ Jmax)
    (Q V Kt Y : ℕ) (hV : 0 < V) (Qs : Finset ℕ)
    (hQs : ∀ q ∈ Qs, 0 < q) (hNwindow : Ns ⊆ Ico V (2 * V)) (hHwindow : Hs ⊆ Icc 1 Y)
    (haux : ∀ l ∈ Ps, l.1.val.1 ∈ Qs ∧ l.2.val.1 ∈ Qs)
    (hG : ∀ l ∈ Ps, (Nat.gcd l.1.val.1 l.2.val.1 : ℝ) ≤ overlapCutoff x)
    (hMs : ∀ m ∈ Ms, (V : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * V)
    (hTs : ∀ t ∈ Ts, (t : ℕ) ≤ Kt)
    (hcap : 4 * ((2 : ℝ) ^ mainBlock / S) * V ≤ N ^ (3 : ℕ))
    (geometry : ∀ cl ∈ Native.actualSharedLabelClasses (Native.actualSharedActiveLabelPairs Ps f mainBlock S),
      ActualClassGeometry A e x mainBlock S Q V Y Kt ℓ Qs Ns Hs dL dR
        (fun _ _ _ _ => 0) 0 0 0 (sign * Native.actualSharedIntegerMain A e) cl) :
    ‖(∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, row l m t *
      ∑ a, ∑ b, Native.actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs ⟨l.1, a⟩ ⟨l.2, b⟩
        d dL dR m t ℓ sign DICutoff.order r M (Cs l) U hw hL hR)‖ ^ 2 ≤
      (U * typeIISharedMellinMass (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)) ^ 2 *
        (Ps.card : ℝ) * Ms.card * Ts.card * N ^ (8 * DITail.omega) *
          ((x ^ IntervalMean.v) ^ 2 * Jmax ^ 2 * (3 + 2 * Real.log qF) ^ 2 *
            (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v) *
              Payment.typeIISource Q ((2 : ℝ) ^ mainBlock / S) V Kt Y)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hCsp := Threshold.spectralConstant_pos
  have hsource : 0 ≤ Payment.typeIISource Q ((2 : ℝ) ^ mainBlock / S) V Kt Y := by
    unfold Payment.typeIISource
    positivity
  apply Native.actualShared_root_box_source_cauchy_M0 hN auxBlock mainBlock S f hf hAux hWF
    β Ns Hs qF hNs Ps hPs Ms Ts d dL dR ℓ hd hS sign r Cs hM hT hCmin hCs hts U
    hw hL hR row hrow hCmax hratio hU (by positivity) hJmax (by positivity)
    (fun m _ => hβ m) hJ
  intro p u v xi
  apply actual_label_source_bound hx hN hNx Ps f mainBlock S Q V Kt Y hS hV Qs Ns Hs
    hQs hNwindow hHwindow haux hG Ms Ts hMs hTs dL dR ℓ hcap
    (fun _ _ _ k => sharedShortIntervalTwist qF xi (fun k => star (β (d * k))) k)
    (-2 * Real.pi * p.2) ((sign : ℝ) * u) (u * v) (sign * Native.actualSharedIntegerMain A e)
  intro cl hcl
  apply (geometry cl hcl).withTest
  intro q₁ q₂ t k
  rw [sharedShortIntervalTwist_norm, norm_star]
  exact hβ k

end
end Erdos287.ClassicalDI.SharedShort
