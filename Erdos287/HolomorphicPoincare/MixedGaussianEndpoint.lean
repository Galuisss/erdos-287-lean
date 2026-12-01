import Erdos287.HolomorphicPoincare.MixedGaussianGrouping
import Erdos287.HolomorphicPoincare.WeightTwoCuspForm

/-! The genuine native weight-two cusp translate is the complete mixed Gaussian endpoint. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped Topology MatrixGroups ModularForm

set_option backward.isDefEq.respectTransparency false

theorem weightTwoFunction_slash_eq_mixedGrouped {u v n : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (hn : 0 < n) (z : UpperHalfPlane) :
    (weightTwoFunction (u * v) n ∣[(2 : ℤ)] normalizerGL w (by omega)) z =
      mixedGroupedGaussianSeries (v := v) (by omega : 0 < u) n 0 z := by
  let hu0 : 0 < u := by omega
  let c : ℂ := ((w.element hu0 1 0 : ℂ) * (z : ℂ) + (w.element hu0 1 1 : ℂ)) ^ (-(2 : ℤ))
  have hL := (gaussianSeries_tendsto_endpoint (N := u * v) hn (w.element hu0 • z)).mul_const c
  have hSL : Tendsto (fun ε : ℝ => (gaussianSeries (u * v) n ε ∣[(2 : ℤ)] normalizerGL w hu0) z)
      (𝓝[>] 0) (𝓝 ((weightTwoFunction (u * v) n ∣[(2 : ℤ)] normalizerGL w hu0) z)) := by
    simpa only [normalizerGL, real_slash_apply, c] using hL
  have he : (fun ε : ℝ => (gaussianSeries (u * v) n ε ∣[(2 : ℤ)] normalizerGL w hu0) z) =ᶠ[𝓝[>] 0]
      (fun ε => mixedGroupedGaussianSeries (v := v) hu0 n ε z) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact gaussianSeries_slash_eq_mixedGrouped w hu hv n hε z
  exact tendsto_nhds_unique (hSL.congr' he) (mixedGroupedGaussianSeries_tendsto hu0 hv hn z)

theorem weightTwoCuspForm_cuspTranslate_eq_mixedGrouped {u v n : ℕ} [NeZero (u * v)] (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hn : 0 < n) (z : UpperHalfPlane) :
    cuspTranslate w (by omega) (weightTwoCuspForm (N := u * v) hn) z =
      mixedGroupedGaussianSeries (v := v) (by omega : 0 < u) n 0 z := by
  change (weightTwoFunction (u * v) n ∣[(2 : ℤ)] normalizerGL w (by omega)) z = _
  exact weightTwoFunction_slash_eq_mixedGrouped w hu hv hn z

end
end Erdos287.HolomorphicPoincare
