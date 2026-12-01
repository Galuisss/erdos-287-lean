import Erdos287.HolomorphicPoincare.SpectralTrace
import Erdos287.HolomorphicPoincare.BesselNormalization
import Erdos287.HolomorphicPoincare.CoefficientNormalization

/-! The classical normalized Petersson trace over actual native holomorphic cusp forms. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate

theorem NativeSpectralBasis.hasSum_normalized_petersson_trace {N w n m : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (2 * w)) (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => ((2 * w - 2).factorial : ℂ) *
      (spectralCoefficient (B.forms i) n * conj (spectralCoefficient (B.forms i) m)))
      ((if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * normalizedBesselKernel (2 * w) n m q.val) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let R : ℂ := (((m : ℝ) / n) ^ (((2 * w - 1 : ℕ) : ℝ) / 2) : ℝ)
  have hh := (B.hasSum_qCoefficient_trace hw hn hm).mul_left R
  have hgeo : R * ((if n = m then 1 else 0) + ∑' q : Modulus N,
      kloostermanSum q.val n m * traceKernel (2 * w) m n q.val) =
      (if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * normalizedBesselKernel (2 * w) n m q.val := by
    rw [mul_add, ← tsum_mul_left]
    congr 1
    · by_cases hnm : n = m
      · subst m
        simp [R, hnR.ne']
      · simp [hnm]
    · apply tsum_congr
      intro q
      dsimp only [R]
      have he := traceKernel_normalization (2 * w) hnR hmR (q.val : ℝ)
      calc
        _ = kloostermanSum q.val n m *
            (((((m : ℝ) / n) ^ (((2 * w - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              traceKernel (2 * w) m n q.val) := by ring
        _ = _ := by rw [he]
  rw [hgeo] at hh
  convert hh using 1
  funext i
  have he := spectralCoefficient_normalization (B.forms i) hn hm
    ((2 * w - 2).factorial : ℝ)
  simp only [Complex.ofReal_natCast] at he
  rw [he]
  unfold peterssonCoefficientScale
  dsimp only [R]
  ring

/-- The complete discrete holomorphic spectral trace, with the genuine endpoint weight two. -/
theorem holomorphic_petersson_trace {N w n m : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    (∑' i : (nativeSpectralBasis N (2 * w)).index,
      ((2 * w - 2).factorial : ℂ) *
        (spectralCoefficient ((nativeSpectralBasis N (2 * w)).forms i) n *
          conj (spectralCoefficient ((nativeSpectralBasis N (2 * w)).forms i) m))) =
      (if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * normalizedBesselKernel (2 * w) n m q.val :=
  ((nativeSpectralBasis N (2 * w)).hasSum_normalized_petersson_trace hw hn hm).tsum_eq

end

end Erdos287.HolomorphicPoincare
