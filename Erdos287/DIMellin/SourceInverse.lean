import Erdos287.DIMellin.FixedSource
import Mathlib.Analysis.Fourier.Inversion

/-! Exact full-plane inversion of the actual native source, including its physical cutoff. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment BesselTransform
open scoped FourierTransform SchwartzMap ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def planeLogPoint (X U V : ℝ) : ℂ := Complex.mk (Real.log X) (Real.log U - Real.log V)

theorem physicalPlane_inverse_all (r : ℕ) (ψ : 𝓢(ℝ, ℂ)) (a X U V : ℝ) :
    (∫ ξ : ℂ, geometricMellinPhase ξ.re X * geometricMellinPhase ξ.im U *
      geometricMellinPhase (-ξ.im) V * physicalPoissonPlaneDensity r ψ a ξ) =
      physicalPoissonPlaneProfile r ψ a (planeLogPoint X U V) := by
  let z := planeLogPoint X U V
  have hinv := DFunLike.congr_fun
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℂ, ℂ)) (physicalPoissonPlaneSchwartz r ψ a)) z
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hinv
  have hphase (ξ : ℂ) : Complex.exp (((2 * Real.pi * inner ℝ ξ z : ℝ) : ℂ) * Complex.I) =
      geometricMellinPhase ξ.re X * geometricMellinPhase ξ.im U * geometricMellinPhase (-ξ.im) V := by
    rw [mul_assoc (geometricMellinPhase ξ.re X) (geometricMellinPhase ξ.im U)
      (geometricMellinPhase (-ξ.im) V), geometricMellinPhase_mul_neg, geometricMellinPhase, ← Complex.exp_add]
    congr 1
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, z, planeLogPoint]
    push_cast
    ring
  simp_rw [hphase, smul_eq_mul] at hinv
  simpa only [physicalPoissonPlaneDensity, physicalPoissonPlaneSchwartz_apply] using hinv

theorem nativeSource_physical_phase (negative : Bool) (τ P P₀ Y : ℝ)
    (hY : 100 * Real.exp 3 ≤ Y) {x : ℝ} (hx : 0 < x) (ξ : ℂ) :
    (nativeSource negative τ P P₀ Y hY ξ).physical x =
      geometricMellinPhase ξ.re (Y * x) *
        physicalPoissonPlaneDensity DICutoff.order (twistedSchwartzPhi DICutoff.order τ)
          (signedSourceFrequency negative P P₀) ξ * (poissonBumpLogTest DICutoff.order Y hY).physical x := by
  rw [nativeSource, twistedPoissonMellinSource_physical,
    LogTest.mellinTwist_physical _ _ (zero_lt_one.trans_le (source_window_one hY)) hx]
  have he : Complex.exp (-Complex.I * ((-2 * Real.pi * ξ.re : ℝ) : ℂ) * (Real.log (Y * x) : ℂ)) =
      geometricMellinPhase ξ.re (Y * x) := by
    unfold geometricMellinPhase
    congr 1
    push_cast
    ring
  rw [he]
  ring

def sourceMellinTerm (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (U V x : ℝ) (ξ : ℂ) : ℂ :=
  geometricMellinPhase ξ.im U * geometricMellinPhase (-ξ.im) V *
    (nativeSource negative τ P P₀ Y hY ξ).physical x

def inverseSourceKernel (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (U V x : ℝ) : ℂ :=
  (poissonBumpLogTest DICutoff.order Y hY).physical x *
    physicalPoissonPlaneProfile DICutoff.order (twistedSchwartzPhi DICutoff.order τ)
      (signedSourceFrequency negative P P₀) (planeLogPoint (Y * x) U V)

theorem sourceMellinTerm_integrable (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (U V : ℝ) {x : ℝ} (hx : 0 < x) : Integrable (sourceMellinTerm negative τ P P₀ Y hY U V x) := by
  have hh := (physicalPoissonPlaneDensity_mellin_integrable DICutoff.order
    (twistedSchwartzPhi DICutoff.order τ) (signedSourceFrequency negative P P₀) (Y * x) U V).const_mul
      ((poissonBumpLogTest DICutoff.order Y hY).physical x)
  apply hh.congr
  exact Filter.Eventually.of_forall fun ξ => by
    rw [sourceMellinTerm, nativeSource_physical_phase negative τ P P₀ Y hY hx]
    ring

theorem sourceMellinTerm_integral (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (U V : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ ξ : ℂ, sourceMellinTerm negative τ P P₀ Y hY U V x ξ) =
      inverseSourceKernel negative τ P P₀ Y hY U V x := by
  calc
    _ = ∫ ξ : ℂ, (poissonBumpLogTest DICutoff.order Y hY).physical x *
        (geometricMellinPhase ξ.re (Y * x) * geometricMellinPhase ξ.im U *
          geometricMellinPhase (-ξ.im) V * physicalPoissonPlaneDensity DICutoff.order
            (twistedSchwartzPhi DICutoff.order τ) (signedSourceFrequency negative P P₀) ξ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        rw [sourceMellinTerm, nativeSource_physical_phase negative τ P P₀ Y hY hx]
        ring
    _ = _ := by rw [integral_const_mul, physicalPlane_inverse_all]; rfl

theorem inverseSourceKernel_on_original_window (negative : Bool) (τ P P₀ Y : ℝ)
    (hY : 100 * Real.exp 3 ≤ Y) {U V x : ℝ} (hx : 0 < x)
    (hX : 1 ≤ Y * x ∧ Y * x ≤ Real.exp 2) (hU : U ∈ Icc (1 : ℝ) 2) (hV : V ∈ Icc (1 : ℝ) 2) :
    inverseSourceKernel negative τ P P₀ Y hY U V x =
      𝓕 (twistedSchwartzPhi DICutoff.order τ)
        ((signedSourceFrequency negative P P₀ * Y) * x * Real.exp ((Real.log U - Real.log V) / 2)) := by
  rw [← sourceMellinTerm_integral negative τ P P₀ Y hY U V hx]
  have hY0 := zero_lt_one.trans_le (source_window_one hY)
  have hi := twistedPoissonMellinSource_inverse DICutoff.order τ Y
    (signedSourceFrequency negative P P₀ * Y) hY hx hX hU hV
  rw [mul_div_cancel_right₀ _ hY0.ne'] at hi
  exact hi.symm

end
end Erdos287.DIMellin
