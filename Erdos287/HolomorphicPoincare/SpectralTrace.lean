import Erdos287.HolomorphicPoincare.EvenWeight
import Erdos287.HolomorphicPoincare.NativeSpectralBasis

/-! The actual discrete holomorphic spectral sum equals the complete arithmetic Petersson trace. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate

def peterssonCoefficientScale (w n : ℕ) : ℝ :=
  ((2 * w - 2).factorial : ℝ) / (4 * Real.pi * n) ^ (2 * w - 1)

lemma peterssonCoefficientScale_pos {w n : ℕ} (hw : 1 ≤ w) (hn : 0 < n) :
    0 < peterssonCoefficientScale w n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold peterssonCoefficientScale
  positivity

/-- Exact Petersson spectral trace over an actually chosen complete native cusp-form family,
valid at every even weight at least two. -/
theorem NativeSpectralBasis.hasSum_qCoefficient_trace {N w n m : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (2 * w)) (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => (peterssonCoefficientScale w m : ℂ) *
      (qCoefficient (B.forms i) n * conj (qCoefficient (B.forms i) m)))
      ((if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * traceKernel (2 * w) m n q.val) := by
  let Pn := evenWeightCuspForm (N := N) hw hn
  let Pm := evenWeightCuspForm (N := N) hw hm
  have hpair (i : B.index) : inner ℂ (peterssonVector Pn) (peterssonVector (B.forms i)) =
      (peterssonCoefficientScale w n : ℂ) * qCoefficient (B.forms i) n :=
    peterssonVector_inner_evenWeight_eq_qCoefficient hw hn (B.forms i)
  have hpair' (i : B.index) : inner ℂ (peterssonVector (B.forms i)) (peterssonVector Pm) =
      (peterssonCoefficientScale w m : ℂ) * conj (qCoefficient (B.forms i) m) := by
    rw [← inner_conj_symm (peterssonVector (B.forms i)) (peterssonVector Pm),
      peterssonVector_inner_evenWeight_eq_qCoefficient hw hm (B.forms i)]
    simp only [map_mul, Complex.conj_ofReal]
    rfl
  have hh := B.hasSum_inner Pn Pm
  have hgram := peterssonVector_gram_evenWeight_bessel_trace (N := N) hw hn hm
  change inner ℂ (peterssonVector Pn) (peterssonVector Pm) = _ at hgram
  rw [hgram] at hh
  simp_rw [hpair, hpair'] at hh
  have hh' := hh.mul_left (peterssonCoefficientScale w n : ℂ)⁻¹
  have hnonzero : (peterssonCoefficientScale w n : ℂ) ≠ 0 := by
    exact_mod_cast (peterssonCoefficientScale_pos hw hn).ne'
  have he (i : B.index) : (peterssonCoefficientScale w n : ℂ)⁻¹ *
      ((peterssonCoefficientScale w n : ℂ) * qCoefficient (B.forms i) n *
        ((peterssonCoefficientScale w m : ℂ) * conj (qCoefficient (B.forms i) m))) =
      (peterssonCoefficientScale w m : ℂ) *
        (qCoefficient (B.forms i) n * conj (qCoefficient (B.forms i) m)) := by
    field_simp
  convert hh' using 1
  · funext i
    exact (he i).symm
  · change _ = (peterssonCoefficientScale w n : ℂ)⁻¹ *
      ((peterssonCoefficientScale w n : ℂ) * _)
    rw [← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]

theorem holomorphic_petersson_spectral_trace {N w n m : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i : (nativeSpectralBasis N (2 * w)).index =>
      (peterssonCoefficientScale w m : ℂ) *
        (qCoefficient ((nativeSpectralBasis N (2 * w)).forms i) n *
          conj (qCoefficient ((nativeSpectralBasis N (2 * w)).forms i) m)))
      ((if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * traceKernel (2 * w) m n q.val) :=
  (nativeSpectralBasis N (2 * w)).hasSum_qCoefficient_trace hw hn hm

end

end Erdos287.HolomorphicPoincare
