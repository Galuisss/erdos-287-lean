import Erdos287.DoubleHeight.MixedNeumannArithmetic
import Erdos287.KuznetsovRadial.SameSignNeumannPetersson
import Erdos287.HolomorphicPoincare.MixedSpectralTrace

/-! The genuine all-even-weight mixed holomorphic spectrum is the discrete odd-J projection. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter BesselTransform MaassPoincare HolomorphicPoincare KuznetsovRadial HolomorphicSieve CuspNormalizer
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma neumannPeterssonWeight_mul_mixed_kernel {u v : ℕ} (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (n m k : ℕ) (q : MixedModulus u v) :
    neumannPeterssonWeight g k *
      (mixedKloostermanSum q m n * normalizedBesselKernel (2 * (k + 1)) n m (mixedRealModulus q)) =
        mixedNeumannArithmeticTerm g n m k q := by
  have hphase : (-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1)) = 1 := by
    rw [← pow_add, show 2 * (k + 1) + 2 * (k + 1) = 4 * (k + 1) by omega, pow_mul]
    norm_num
  have hn : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq : (mixedRealModulus q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mixedRealModulus_ne_zero hu q)
  unfold neumannPeterssonWeight normalizedBesselKernel mixedNeumannArithmeticTerm neumannTerm
  rw [hn]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  calc
    _ = (2 * ((2 * k + 1 : ℕ) : ℂ)) * holomorphicTransform g.physical (2 * k + 1) *
        (mixedKloostermanSum q m n / (mixedRealModulus q : ℂ)) *
        Complex.besselJ ((2 * k + 1 : ℕ) : ℂ)
          (4 * (Real.pi : ℂ) * (Real.sqrt ((n : ℝ) * m) : ℂ) / (mixedRealModulus q : ℂ)) *
        ((-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1))) := by
      field_simp
      <;> ring
    _ = _ := by rw [hphase]; ring

def mixedNeumannHolomorphicSpectrum {u v : ℕ} [NeZero (u * v)] (A : Data u v) (hu : 0 < u)
    {Y : ℝ} (g : LogTest Y) (n m : ℕ) : ℂ :=
  ∑' k : ℕ, neumannPeterssonWeight g k *
    ∑' i : (nativeSpectralBasis (u * v) (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nativeSpectralBasis (u * v) (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient (cuspTranslate A.inverse hu
            ((nativeSpectralBasis (u * v) (2 * (k + 1))).forms i)) m))

theorem mixedNeumannHolomorphicSpectrum_eq {u v : ℕ} [NeZero (u * v)] (A : Data u v)
    (hu : 1 < u) (hv : 0 < v) {Y : ℝ} (g : LogTest Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    mixedNeumannHolomorphicSpectrum A (by omega) g n m =
      ∑' q : MixedModulus u v, mixedKloostermanSum q m n / (mixedRealModulus q : ℂ) *
        neumannProjection g ((((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ)) := by
  have hs := (summable_norm_mixedNeumannArithmeticTerm (by omega : 0 < u) hv g n m hm).of_norm
  unfold mixedNeumannHolomorphicSpectrum
  trans ∑' k : ℕ, ∑' q : MixedModulus u v, mixedNeumannArithmeticTerm g n m k q
  · apply tsum_congr
    intro k
    rw [holomorphic_mixed_petersson_trace A hu hv (by omega : 1 ≤ k + 1) hn hm, ← tsum_mul_left]
    exact tsum_congr (fun q => neumannPeterssonWeight_mul_mixed_kernel (by omega : 0 < u) g n m k q)
  · rw [← hs.tsum_comm]
    apply tsum_congr
    intro q
    rw [neumannProjection, ← tsum_mul_left]
    rfl

end
end Erdos287.DoubleHeight
