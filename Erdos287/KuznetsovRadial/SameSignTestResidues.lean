import Erdos287.KuznetsovRadial.SameSignResidues
import Erdos287.KuznetsovRadial.SameSignTestOrder

/-! Genuine holomorphic pole coefficients of the actual source same-sign transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1600000

def normalizedSameSignTransform {Y : ℝ} (g : LogTest Y) (t : ℂ) : ℂ :=
  (Real.pi : ℂ) / (Complex.I * Complex.sinh (2 * (Real.pi : ℂ) * t)) *
    (besselIntegral g (2 * Complex.I * t) - besselIntegral g (-2 * Complex.I * t))

lemma normalizedSameSignTransform_eq_integral {Y : ℝ} (g : LogTest Y) (t : ℂ) :
    normalizedSameSignTransform g t =
      ∫ u : ℝ, normalizedSameSignKernel t (Real.exp u) * g.profile u := by
  unfold normalizedSameSignTransform besselIntegral normalizedSameSignKernel
  rw [← integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _), ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by dsimp only; ring)

lemma normalizedSameSignTransform_eq {Y : ℝ} (g : LogTest Y) {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sinh ((Real.pi : ℂ) * t) ≠ 0) (hc : Complex.cosh ((Real.pi : ℂ) * t) ≠ 0) :
    normalizedSameSignTransform g t = sameSignTransform g.physical t / Complex.cosh ((Real.pi : ℂ) * t) := by
  rw [normalizedSameSignTransform_eq_integral, sameSignTransform_eq_logIntegral,
    div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [normalizedSameSignKernel_eq ht hs hc]
  simp only [div_eq_mul_inv]
  ring

lemma besselIntegral_difference_holomorphicPole {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    besselIntegral g (2 * Complex.I * holomorphicPole k) -
      besselIntegral g (-2 * Complex.I * holomorphicPole k) =
        -2 * holomorphicTransform g.physical (2 * k + 1) := by
  rw [holomorphicTransform_eq_logIntegral]
  unfold besselIntegral
  rw [← integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _), ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [← sub_mul, nativeJ_difference_holomorphicPole]
  ring

/-- The actual normalized same-sign source transform has exactly the odd-J holomorphic
transform as its simple-pole coefficient. -/
theorem normalizedSameSignTransform_holomorphicPole_limit {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    Tendsto (fun t : ℂ => (t - holomorphicPole k) * normalizedSameSignTransform g t)
      (𝓝[≠] (holomorphicPole k)) (𝓝 (-Complex.I * holomorphicTransform g.physical (2 * k + 1))) := by
  have hJ := continuous_besselIntegral_order g
  have hp : Continuous (fun t : ℂ => besselIntegral g (2 * Complex.I * t)) := hJ.comp (by fun_prop)
  have hm : Continuous (fun t : ℂ => besselIntegral g (-2 * Complex.I * t)) := hJ.comp (by fun_prop)
  have hh := ((tendsto_holomorphicPole_reciprocal k).mul_const ((Real.pi : ℂ) / Complex.I)).mul
    ((hp.sub hm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [Pi.sub_apply] at hh
  rw [besselIntegral_difference_holomorphicPole] at hh
  have hconst : ((-2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.I)) * (-2) = -Complex.I := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    <;> simp [Complex.I_sq]
  have hv : ((-2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.I)) *
      (-2 * holomorphicTransform g.physical (2 * k + 1)) =
        -Complex.I * holomorphicTransform g.physical (2 * k + 1) := by rw [← mul_assoc, hconst]
  rw [hv] at hh
  convert hh using 1
  funext t
  unfold normalizedSameSignTransform
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end

end Erdos287.KuznetsovRadial
