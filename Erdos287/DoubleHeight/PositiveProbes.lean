module

public import Erdos287.DoubleHeight.FourierTensor
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Genuine compact positive-height probes from the separated logarithmic Fourier factors. -/

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

def positiveProbe (χ : ℝ → ℝ) (t a : ℝ) : ℂ :=
  if 0 < a then logProbe χ t (Real.log a) else 0

lemma positiveProbe_support {χ : ℝ → ℝ} {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) {a : ℝ} (ha : positiveProbe χ t a ≠ 0) :
    Real.exp A ≤ a ∧ a ≤ Real.exp B := by
  have hap : 0 < a := by by_contra h; exact ha (by simp only [positiveProbe, ite_eq_right h])
  have hχa : χ (Real.log a) ≠ 0 := by
    intro hz
    exact ha (by simp only [positiveProbe, ite_eq_left hap, logProbe, hz, Complex.ofReal_zero, zero_mul])
  have hs := hχ _ hχa
  constructor
  · simpa only [Real.exp_log hap] using Real.exp_le_exp.mpr hs.1
  · simpa only [Real.exp_log hap] using Real.exp_le_exp.mpr hs.2

lemma positiveProbe_zero_below {χ : ℝ → ℝ} {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) {a : ℝ} (ha : a < Real.exp A) :
    positiveProbe χ t a = 0 := by
  by_contra h
  exact (not_lt_of_ge (positiveProbe_support hχ t h).1) ha

lemma positiveProbe_continuous {χ : ℝ → ℝ} (hc : Continuous χ) {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) : Continuous (positiveProbe χ t) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases ha : 0 < a
  · have hlog : ContinuousAt Real.log a := Real.continuousAt_log ha.ne'
    have hχlog := (Complex.continuous_ofReal.comp hc).continuousAt.comp (f := Real.log) (x := a) hlog
    have hphase : ContinuousAt (fun a : ℝ =>
        Complex.exp (((2 * Real.pi * t * Real.log a : ℝ) : ℂ) * Complex.I)) a := by fun_prop
    apply (hχlog.mul hphase).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ha] with b hb
    simp only [positiveProbe, ite_eq_left hb, logProbe, Function.comp_apply, Pi.mul_apply]
  · have hb : a < Real.exp A := lt_of_le_of_lt (le_of_not_gt ha) (Real.exp_pos A)
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hb] with b hb
    exact positiveProbe_zero_below hχ t hb

lemma positiveProbe_hasCompactSupport {χ : ℝ → ℝ} {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) : HasCompactSupport (positiveProbe χ t) := by
  apply HasCompactSupport.intro (K := Icc (Real.exp A) (Real.exp B)) isCompact_Icc
  intro a ha
  by_contra h
  exact ha (positiveProbe_support hχ t h)

lemma positiveProbe_norm (χ : ℝ → ℝ) (t a : ℝ) :
    ‖positiveProbe χ t a‖ = if 0 < a then |χ (Real.log a)| else 0 := by
  by_cases ha : 0 < a <;> simp only [positiveProbe, ha, ↓reduceIte, logProbe_norm, norm_zero]

lemma positiveProbe_apply_exp (χ : ℝ → ℝ) (t u : ℝ) :
    positiveProbe χ t (Real.exp u) = logProbe χ t u := by
  simp only [positiveProbe, ite_eq_left (Real.exp_pos _), Real.log_exp]

lemma physical_fourier_tensor_decomposition (B : SchwartzMap Plane ℂ) (χ ψ : ℝ → ℝ)
    (hχ : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψ : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    B !₂[Real.log a, Real.log b] =
      ∫ ξ : Plane, (𝓕 B) ξ * (positiveProbe χ (ξ 0) a * star (positiveProbe ψ (-ξ 1) b)) := by
  simpa only [positiveProbe, ite_eq_left ha, ite_eq_left hb] using fourier_tensor_decomposition B χ ψ hχ hψ (Real.log a) (Real.log b)

end
end Erdos287.DoubleHeight
