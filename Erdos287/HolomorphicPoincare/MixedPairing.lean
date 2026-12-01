import Erdos287.HolomorphicPoincare.SpectralTrace
import Erdos287.HolomorphicSieve.CuspInverse

/-! The actual complete holomorphic spectral pairing between two normalized cusps. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

theorem NativeSpectralBasis.hasSum_cusp_qCoefficient_trace {u v w n m : ℕ} [NeZero (u * v)]
    (B : NativeSpectralBasis (u * v) (2 * w)) (A : Data u v) (hu : 0 < u)
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => (peterssonCoefficientScale w m : ℂ) *
      (qCoefficient (B.forms i) n * conj (qCoefficient (cuspTranslate A.inverse hu (B.forms i)) m)))
      (qCoefficient (cuspTranslate A hu (evenWeightCuspForm (N := u * v) hw hm)) n) := by
  let Pn := evenWeightCuspForm (N := u * v) hw hn
  let Pm := evenWeightCuspForm (N := u * v) hw hm
  have hpair (i : B.index) : inner ℂ (peterssonVector Pn) (peterssonVector (B.forms i)) =
      (peterssonCoefficientScale w n : ℂ) * qCoefficient (B.forms i) n :=
    peterssonVector_inner_evenWeight_eq_qCoefficient hw hn (B.forms i)
  have hpair' (i : B.index) : inner ℂ (peterssonVector (B.forms i)) (peterssonVector (cuspTranslate A hu Pm)) =
      (peterssonCoefficientScale w m : ℂ) * conj (qCoefficient (cuspTranslate A.inverse hu (B.forms i)) m) := by
    have he := peterssonVector_inner_cuspTranslate_left A hu Pm (B.forms i)
    rw [peterssonVector_inner_evenWeight_eq_qCoefficient hw hm] at he
    rw [← inner_conj_symm (peterssonVector (B.forms i)) (peterssonVector (cuspTranslate A hu Pm)), he]
    simp only [map_mul, Complex.conj_ofReal]
    rfl
  have hh := B.hasSum_inner Pn (cuspTranslate A hu Pm)
  have hgram := peterssonVector_inner_evenWeight_eq_qCoefficient hw hn (cuspTranslate A hu Pm)
  change inner ℂ (peterssonVector Pn) (peterssonVector (cuspTranslate A hu Pm)) = _ at hgram
  rw [hgram] at hh
  simp_rw [hpair, hpair'] at hh
  have hh' := hh.mul_left (peterssonCoefficientScale w n : ℂ)⁻¹
  have hnonzero : (peterssonCoefficientScale w n : ℂ) ≠ 0 := by
    exact_mod_cast (peterssonCoefficientScale_pos hw hn).ne'
  convert hh' using 1
  · funext i
    field_simp
  · change _ = (peterssonCoefficientScale w n : ℂ)⁻¹ * ((peterssonCoefficientScale w n : ℂ) * _)
    rw [← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]

end
end Erdos287.HolomorphicPoincare
