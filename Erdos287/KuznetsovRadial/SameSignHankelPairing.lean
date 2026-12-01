import Erdos287.KuznetsovRadial.SameSignHankelSchwartz
import Erdos287.KuznetsovRadial.SameSignHankelInversion

/-! The genuine radial Schwartz Plancherel pairing behind the native J Hankel transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate ComplexInnerProductSpace

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def schwartzProductConj (F G : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) F
    (G.postcompCLM Complex.conjCLE.toContinuousLinearMap)

lemma schwartzProductConj_apply (F G : SchwartzMap ℂ ℂ) (z : ℂ) :
    schwartzProductConj F G z = F z * conj (G z) := by
  change F z * Complex.conjCLE (G z) = _
  rw [Complex.conjCLE_apply]

theorem radialSchwartzPair_integral (F G : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (hG : ∀ z : ℂ, G z = G (‖z‖ : ℝ)) :
    (∫ z : ℂ, F z * conj (G z)) = (2 * Real.pi : ℂ) *
      ∫ r : ℝ in Ioi 0, (r : ℂ) * (F r * conj (G r)) := by
  let H := schwartzProductConj F G
  have hH : ∀ z : ℂ, H z = H (‖z‖ : ℝ) := by
    intro z
    simp only [H, schwartzProductConj_apply]
    rw [hF z, hG z]
  have hh := radialSchwartz_fourier_real H hH 0
  have hzero : (𝓕 H : SchwartzMap ℂ ℂ) 0 = ∫ z : ℂ, H z := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simp
  have hJ : nativeJNat 0 0 = 1 := by simp [nativeJNat, Complex.besselJ_zero]
  rw [Complex.ofReal_zero, hzero] at hh
  simpa only [zero_mul, mul_zero, Complex.ofReal_zero, hJ, one_mul, H, schwartzProductConj_apply,
    Complex.ofReal_mul, Complex.ofReal_ofNat] using hh

theorem radialSchwartzPair_plancherel (F G : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (hG : ∀ z : ℂ, G z = G (‖z‖ : ℝ))
    (hFF : ∀ z : ℂ, (𝓕 F : SchwartzMap ℂ ℂ) z = (𝓕 F : SchwartzMap ℂ ℂ) (‖z‖ : ℝ))
    (hFG : ∀ z : ℂ, (𝓕 G : SchwartzMap ℂ ℂ) z = (𝓕 G : SchwartzMap ℂ ℂ) (‖z‖ : ℝ)) :
    (∫ r : ℝ in Ioi 0, (r : ℂ) * (F r * conj (G r))) =
      ∫ r : ℝ in Ioi 0, (r : ℂ) * ((𝓕 F : SchwartzMap ℂ ℂ) r * conj ((𝓕 G : SchwartzMap ℂ ℂ) r)) := by
  have hh := SchwartzMap.integral_inner_fourier_fourier G F
  simp only [RCLike.inner_apply] at hh
  have he : (∫ z : ℂ, (𝓕 F : SchwartzMap ℂ ℂ) z * conj ((𝓕 G : SchwartzMap ℂ ℂ) z)) =
      ∫ z : ℂ, F z * conj (G z) := by
    simpa only [mul_comm] using hh
  rw [radialSchwartzPair_integral _ _ hFF hFG, radialSchwartzPair_integral F G hF hG] at he
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (mul_left_cancel₀ hπ he).symm

end

end Erdos287.KuznetsovRadial
