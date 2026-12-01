import Erdos287.HolomorphicPoincare.MixedPairing
import Erdos287.HolomorphicPoincare.MixedEvenWeight
import Erdos287.HolomorphicPoincare.MixedCoefficientNormalization
import Erdos287.HolomorphicPoincare.BesselNormalization

/-! The complete normalized native mixed Petersson spectrum in every even weight at least two. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

theorem NativeSpectralBasis.hasSum_mixed_qCoefficient_trace {u v k n m : ℕ} [NeZero (u * v)]
    (B : NativeSpectralBasis (u * v) (2 * k)) (A : Data u v) (hu : 1 < u) (hv : 0 < v)
    (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => (peterssonCoefficientScale k m : ℂ) *
      (qCoefficient (B.forms i) n * conj (qCoefficient (cuspTranslate A.inverse (by omega) (B.forms i)) m)))
      (∑' q : MixedModulus u v, mixedKloostermanSum q m n * traceKernel (2 * k) m n (mixedRealModulus q)) := by
  have hh := B.hasSum_cusp_qCoefficient_trace A (by omega) hk hn hm
  rw [qCoefficient_evenWeightCuspTranslate_bessel_trace A hu hv hk hm hn] at hh
  exact hh

theorem NativeSpectralBasis.hasSum_mixed_normalized_petersson_trace {u v k n m : ℕ} [NeZero (u * v)]
    (B : NativeSpectralBasis (u * v) (2 * k)) (A : Data u v) (hu : 1 < u) (hv : 0 < v)
    (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => ((2 * k - 2).factorial : ℂ) *
      (spectralCoefficient (B.forms i) n *
        conj (spectralCoefficient (cuspTranslate A.inverse (by omega) (B.forms i)) m)))
      (∑' q : MixedModulus u v, mixedKloostermanSum q m n *
        normalizedBesselKernel (2 * k) n m (mixedRealModulus q)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let R : ℂ := (((m : ℝ) / n) ^ (((2 * k - 1 : ℕ) : ℝ) / 2) : ℝ)
  have hh := (B.hasSum_mixed_qCoefficient_trace A hu hv hk hn hm).mul_left R
  have hgeo : R * (∑' q : MixedModulus u v,
      mixedKloostermanSum q m n * traceKernel (2 * k) m n (mixedRealModulus q)) =
      ∑' q : MixedModulus u v, mixedKloostermanSum q m n * normalizedBesselKernel (2 * k) n m (mixedRealModulus q) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro q
    dsimp only [R]
    have he := traceKernel_normalization (2 * k) hnR hmR (mixedRealModulus q)
    calc
      _ = mixedKloostermanSum q m n *
          (((((m : ℝ) / n) ^ (((2 * k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * traceKernel (2 * k) m n (mixedRealModulus q)) := by ring
      _ = _ := by rw [he]
  rw [hgeo] at hh
  convert hh using 1
  funext i
  have he := spectralCoefficient_cross_normalization (B.forms i)
    (cuspTranslate A.inverse (by omega) (B.forms i)) hn hm ((2 * k - 2).factorial : ℝ)
  simp only [Complex.ofReal_natCast] at he
  rw [he]
  unfold peterssonCoefficientScale
  dsimp only [R]
  ring

theorem holomorphic_mixed_petersson_trace {u v k n m : ℕ} [NeZero (u * v)] (A : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    (∑' i : (nativeSpectralBasis (u * v) (2 * k)).index, ((2 * k - 2).factorial : ℂ) *
      (spectralCoefficient ((nativeSpectralBasis (u * v) (2 * k)).forms i) n *
        conj (spectralCoefficient (cuspTranslate A.inverse (by omega)
          ((nativeSpectralBasis (u * v) (2 * k)).forms i)) m))) =
      ∑' q : MixedModulus u v, mixedKloostermanSum q m n * normalizedBesselKernel (2 * k) n m (mixedRealModulus q) :=
  ((nativeSpectralBasis (u * v) (2 * k)).hasSum_mixed_normalized_petersson_trace A hu hv hk hn hm).tsum_eq

end
end Erdos287.HolomorphicPoincare
