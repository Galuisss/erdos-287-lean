import Erdos287.HolomorphicPoincare.MixedGaussianParameters
import Erdos287.HolomorphicPoincare.MixedGaussianLimit
import Erdos287.HolomorphicPoincare.GaussianGrouping

/-! The true Gaussian cusp translate equals the complete convergent mixed arithmetic grouping. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm

set_option backward.isDefEq.respectTransparency false

theorem gaussianSeries_slash_eq_mixedGrouped {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) (z : UpperHalfPlane) :
    (gaussianSeries (u * v) n ε ∣[(2 : ℤ)] normalizerGL w (by omega)) z =
      mixedGroupedGaussianSeries (v := v) (by omega : 0 < u) n ε z := by
  classical
  let hu0 : 0 < u := by omega
  let F : MixedRowParameters u v → ℂ := fun p => realGaussianTerm n ε ((mixedParameterData p).element hu0) z
  let c : ℂ := ((w.element hu0 1 0 : ℂ) * (z : ℂ) + (w.element hu0 1 1 : ℂ)) ^ (-(2 : ℤ))
  have hpoint (p : MixedRowParameters u v) :
      gaussianTerm n ε (mixedParametersCosetEquiv w hu hv p) (w.element hu0 • z) * c = F p := by
    have he := congrFun (gaussianTerm_slash_mixedParameters w hu hv n ε p) z
    rw [show normalizerGL w hu0 = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu0) from rfl,
      real_slash_apply] at he
    exact he
  have hparam : Summable F := by
    have hi := ((summable_gaussianTerm (N := u * v) n hε (w.element hu0 • z)).mul_right c).comp_injective
      (mixedParametersCosetEquiv w hu hv).injective
    exact hi.congr hpoint
  have hseries : (gaussianSeries (u * v) n ε ∣[(2 : ℤ)] normalizerGL w hu0) z = ∑' p, F p := by
    rw [show normalizerGL w hu0 = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu0) from rfl,
      real_slash_apply]
    change (∑' q : CuspCoset (u * v), gaussianTerm n ε q (w.element hu0 • z)) * c = _
    rw [← tsum_mul_right, ← (mixedParametersCosetEquiv w hu hv).tsum_eq]
    exact tsum_congr hpoint
  rw [hseries, hparam.tsum_sigma]
  change (∑' q : MixedModulus u v, ∑' p : (ZMod (v * q.val))ˣ × ℤ, F ⟨q, p⟩) = _
  apply tsum_congr
  intro q
  have hq := hparam.sigma_factor q
  have hcomm : (∑' d : (ZMod (v * q.val))ˣ, ∑' k : ℤ, F ⟨q, d, k⟩) =
      ∑' k : ℤ, ∑' d : (ZMod (v * q.val))ˣ, F ⟨q, d, k⟩ := hq.tsum_comm.symm
  calc
    _ = ∑' k : ℤ, ∑ d : (ZMod (v * q.val))ˣ, F ⟨q, d, k⟩ := by
      rw [hq.tsum_prod, hcomm]
      simp only [tsum_fintype]
    _ = ∑' k : ℤ, (1 / (mixedRealModulus q : ℂ) ^ 2) *
        reciprocalBlock (v * q.val) (mixedReciprocalFrequency n q)
          (gaussianLineKernel n (mixedRealModulus q) ε z.im) z.re k := by
      apply tsum_congr
      intro k
      simp only [F, mixedGaussian_parameterRow]
      calc
        _ = (1 / (mixedRealModulus q : ℂ) ^ 2) * ∑ d : (ZMod (v * q.val))ˣ,
            Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (d : ZMod (v * q.val)) *
              gaussianLineKernel n (mixedRealModulus q) ε z.im ((z.re + k) + ((d : ZMod (v * q.val)).val : ℝ) / (v * q.val : ℕ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          ring
        _ = _ := by rw [sum_unit_reciprocal_eq_range]
    _ = _ := by rw [tsum_mul_left]; rfl

end
end Erdos287.HolomorphicPoincare
