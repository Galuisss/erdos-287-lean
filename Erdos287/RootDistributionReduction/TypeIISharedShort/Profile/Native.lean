import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Envelope
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedScale

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order fixedSourceConstant

theorem typeIIShared_twisted_support (r : ℕ) (τ : ℝ) :
    Function.support (twistedSchwartzPhi r τ : ℝ → ℂ) ⊆ Ioc (0 : ℝ) 5 := by
  intro x hx
  have hh := twistedSchwartzPhi_tsupport r τ (subset_tsupport _ hx)
  exact mem_Ioc.mpr ⟨by linarith only [hh.1], hh.2⟩

theorem typeIIShared_twisted_double_fourier (r : ℕ) (τ : ℝ) {M C s t j U : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hs : 0 < s) (ht : t ≠ 0) (hj : j = t * s)
    (hU : 5 * M / (C * s) ≤ U) (h : ℝ) :
    ((M / (C * s) : ℝ) : ℂ) * (𝓕 (twistedSchwartzPhi r τ)) (M * h / (C * s)) =
      ∫ z in Ioc 0 U, typeIISharedExp (-h * z) *
        ∫ v : ℝ, (((|M * t / C| : ℝ) : ℂ) *
          (𝓕 (twistedSchwartzPhi r τ)) (M * t / C * v) * typeIISharedExp (j * z * v)) := by
  apply typeIIShared_double_fourier _ hM hC hs ht hj (typeIIShared_twisted_support r τ)
  have he : (5 : ℝ) / (C * s / M) = 5 * M / (C * s) := by field_simp
  rw [he]
  exact hU

theorem typeIIShared_twisted_quadratic_decay (τ y : ℝ) :
    (1 + |y|) ^ 2 * ‖(𝓕 (twistedSchwartzPhi DICutoff.order τ)) y‖ ≤
      fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ) := by
  simpa only [iteratedDeriv_zero, Real.exp_zero, mul_one] using
    twistedPhiFourier_log_global_fixed τ (j := 0) (by norm_num) y 0

theorem typeIIShared_twisted_envelope (τ : ℝ) {A a a₀ : ℝ}
    (ha₀ : 0 < a₀) (hmin : a₀ ≤ |a|) (hmax : |a| ≤ A) (j h z v : ℝ) :
    ‖typeIISharedDoubleKernel (twistedSchwartzPhi DICutoff.order τ) a j h z v‖ ≤
      typeIISharedProfileEnvelope (fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ)) A a₀ v :=
  typeIISharedDoubleKernel_envelope _ (by positivity) ha₀ hmin hmax
    (typeIIShared_twisted_quadratic_decay τ) j h z v

end
end Erdos287.PairPrimeMoment
