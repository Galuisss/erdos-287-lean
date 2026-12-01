import Erdos287.KuznetsovRadial.SameSignLocalTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Actual local dilations of DI tests separate continuous functions at every logarithmic height. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

/-- The actual compact DI test family suffices for pointwise dual inversion on the whole positive axis. -/
theorem continuous_eq_zero_of_dilatedLogTests {f : ℝ → ℂ} (hf : Continuous f)
    (hpair : ∀ {Z : ℝ} (h : LogTest Z), 0 < Z → ∀ a : ℝ, 1 ≤ a →
      (∫ u : ℝ, f u * conj (dilatedPhysical h a (Real.exp u))) = 0) :
    ∀ c : ℝ, f c = 0 := by
  intro c
  have hzero : ∀ᵐ u : ℝ, u ∈ Ioo (c - 1) (c + 1) → f u = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrable.locallyIntegrableOn (Ioo (c - 1) (c + 1)))
    intro φ hφ hcφ hsφ
    have hs : Function.support φ ⊆ Ioo (c - 1) (c + 1) :=
      (subset_tsupport φ).trans hsφ
    have hh := hpair (localLogTest c φ hφ hs) (localTestScale_pos c)
      (localTestDilation c) (localTestDilation_one_le c)
    calc
      _ = ∫ u : ℝ, f u * conj (dilatedPhysical (localLogTest c φ hφ hs)
          (localTestDilation c) (Real.exp u)) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun u => by
          dsimp only
          rw [localLogTest_dilatedPhysical_exp, Complex.conj_ofReal, Complex.real_smul]
          ring)
      _ = 0 := hh
  have hre : f =ᵐ[volume.restrict (Ioo (c - 1) (c + 1))] (0 : ℝ → ℂ) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hzero
  exact Measure.eqOn_open_of_ae_eq hre isOpen_Ioo hf.continuousOn continuousOn_const ⟨by linarith, by linarith⟩

end

end Erdos287.KuznetsovRadial
