module

public import Erdos287.MaassPoincare.CuspInfinitySpace
public import Erdos287.MaassPoincare.CoreApproximation

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ContDiff ComplexConjugate

noncomputable section

/-- All genuine horocycle Fourier coefficients separate the actual quotient `L²` space. -/
theorem eq_zero_of_fourier_eq_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N))
    (hu : ∀ n : ℤ, ∀ᵐ y : ℝ, 0 < y →
      heightFourierCoefficient (surfaceL2Lift u) n y = 0) : u = 0 := by
  have htest (n : ℤ) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
      (b B : ℝ) (hb : 0 < b)
      (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
      inner ℂ u (poincareL2 hN n hφ.continuous hb hcut) = 0 := by
    rw [SpectralProbe.surfaceL2_inner_poincare_eq_height hN u n hφ.continuous hb hcut]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (hu n), ae_restrict_mem measurableSet_Ioi] with y hy hypos
    simp only [hy hypos, map_zero, mul_zero, smul_zero, Pi.zero_apply]
  let L : (Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)) →ₗ[ℂ] ℂ :=
    (innerSL ℂ u).toLinearMap.comp (LinearMap.fst ℂ _ _)
  have hspan : poincareCoreGraph hN ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro p ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
    exact htest n φ hφ b B hb hcut
  have hcore : ∀ v ∈ (poincareCoreOperator hN).domain, inner ℂ u v = 0 := by
    intro v hv
    exact hspan (poincareCoreOperator_mem_graph hN ⟨v, hv⟩)
  have hzero : (innerSL ℂ u) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact (poincareCoreOperator_dense_domain hN).induction
      hcore (isClosed_eq (innerSL ℂ u).continuous continuous_const) v
  have hh : inner ℂ u u = 0 := congrArg (fun L : Lp ℂ 2 (quotientArea N) →L[ℂ] ℂ => L u) hzero
  exact inner_self_eq_zero.mp hh

/-- On the actual zero-constant-term subspace, the nonzero Fourier modes already separate vectors. -/
theorem eq_zero_of_cuspidal_fourier_eq_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (hcusp : u ∈ cuspInfinitySpace hN)
    (hu : ∀ n : ℤ, n ≠ 0 → ∀ᵐ y : ℝ, 0 < y →
      heightFourierCoefficient (surfaceL2Lift u) n y = 0) : u = 0 := by
  apply eq_zero_of_fourier_eq_zero hN u
  intro n
  by_cases hn : n = 0
  · subst n
    exact zeroMode_of_mem_cuspInfinitySpace hN u hcusp
  · exact hu n hn

end

end Erdos287.SpectralGap
