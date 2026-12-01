import Erdos287.HolomorphicPoincare.GaussianDomination
import Erdos287.HolomorphicPoincare.GaussianUnfolding
import Erdos287.HolomorphicPoincare.GaussianRadial

/-! Exact native Petersson pairing at the genuine holomorphic weight-two endpoint. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve Filter
open scoped Topology

/-- The native weight-two Poincaré cusp form represents the actual Fourier coefficient functional. -/
theorem petersson_weightTwoCuspForm_eq_qCoefficient {N n : ℕ} [NeZero N] (hn : 0 < n)
    (f : Forms N 2) :
    (∫ z in congruenceDomain N, petersson 2 (weightTwoCuspForm (N := N) hn) f z) =
      ((4 * Real.pi * n)⁻¹ : ℝ) * qCoefficient f n := by
  have hL := integral_petersson_gaussianSeries_tendsto hn f
  have hR := ((Complex.continuous_ofReal.tendsto _).comp (gaussianRadial_tendsto hn)).mul_const
    (qCoefficient f n)
  have he : (fun ε : ℝ => ∫ z in congruenceDomain N,
      petersson 2 (gaussianSeries N n ε) f z) =ᶠ[𝓝[>] 0]
        (fun ε => (gaussianRadial n ε : ℂ) * qCoefficient f n) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [petersson_gaussianSeries_unfold hn hε f, integral_petersson_gaussianSeed hn hε f]
  exact tendsto_nhds_unique (hL.congr' he) hR

theorem peterssonVector_inner_weightTwo_eq_qCoefficient {N n : ℕ} [NeZero N]
    (hn : 0 < n) (f : Forms N 2) :
    inner ℂ (peterssonVector (weightTwoCuspForm (N := N) hn)) (peterssonVector f) =
      ((4 * Real.pi * n)⁻¹ : ℝ) * qCoefficient f n := by
  rw [peterssonVector_inner]
  simp only [Nat.cast_ofNat]
  exact petersson_weightTwoCuspForm_eq_qCoefficient hn f

/-- The genuine native weight-two Gram matrix has the complete absolutely convergent `J₁` trace. -/
theorem peterssonVector_gram_weightTwo_bessel_trace {N n m : ℕ} [NeZero N]
    (hn : 0 < n) (hm : 0 < m) :
    inner ℂ (peterssonVector (weightTwoCuspForm (N := N) hn))
      (peterssonVector (weightTwoCuspForm (N := N) hm)) =
        ((4 * Real.pi * n)⁻¹ : ℝ) * ((if n = m then 1 else 0) +
          ∑' q : Modulus N, kloostermanSum q.val n m * traceKernel 2 m n q.val) := by
  rw [peterssonVector_inner_weightTwo_eq_qCoefficient hn,
    qCoefficient_weightTwoCuspForm hm, weightTwoCoefficient, if_neg (Nat.ne_of_gt hn)]

end

end Erdos287.HolomorphicPoincare
