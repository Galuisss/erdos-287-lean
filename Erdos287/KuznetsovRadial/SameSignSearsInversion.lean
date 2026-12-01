import Erdos287.KuznetsovRadial.SameSignInversePairing

/-! Actual pointwise Sears–Titchmarsh inversion on the entire positive physical axis. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def sameSignSearsResidual {Y : ℝ} (g : LogTest Y) (u : ℝ) : ℂ :=
  g.profile u - neumannProjection g (Real.exp u) - sameSignSearsInverseLog g u

lemma continuous_sameSignSearsResidual {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (sameSignSearsResidual g) := by
  have hN : Continuous (fun u : ℝ => neumannProjection g (Real.exp u)) :=
    (differentiable_neumannProjection g).continuous.comp (Complex.continuous_ofReal.comp Real.continuous_exp)
  exact (g.smooth.continuous.sub hN).sub (continuous_sameSignSearsInverseLog g hY)

theorem sameSignSearsResidual_pairing_zero {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    (∫ u : ℝ, sameSignSearsResidual g u * conj (dilatedPhysical h a (Real.exp u))) = 0 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let φ := dilatedLogDual h a
  have hφ : Continuous φ := continuous_dilatedLogDual h a
  have hcφ : HasCompactSupport φ := compact_dilatedLogDual h a
  have hN : Continuous (fun u : ℝ => neumannProjection g (Real.exp u)) :=
    (differentiable_neumannProjection g).continuous.comp (Complex.continuous_ofReal.comp Real.continuous_exp)
  have hG : Integrable (fun u : ℝ => g.profile u * φ u) :=
    (g.smooth.continuous.mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
  have hNP : Integrable (fun u : ℝ => neumannProjection g (Real.exp u) * φ u) :=
    (hN.mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
  have hI : Integrable (fun u : ℝ => sameSignSearsInverseLog g u * φ u) :=
    ((continuous_sameSignSearsInverseLog g hY).mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
  have hw := physical_dilated_pairing_eq_neumann_add_sears g h hY hZ ha
  rw [dilated_physical_pairing_log g.physical h ha0,
    dilated_physical_pairing_log (fun x : ℝ => neumannProjection g x) h ha0] at hw
  simp only [LogTest.physical, ite_eq_left (Real.exp_pos _), Real.log_exp] at hw
  have hi : (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t =
      ∫ u : ℝ, sameSignSearsInverseLog g u * φ u := by
    symm
    have hh := sameSignSearsInverseLog_dilated_pairing g h hY ha0
    simpa only [dilatedPhysical_exp h ha0, dilatedLogDual, φ] using hh
  rw [hi] at hw
  simp_rw [dilatedPhysical_exp h ha0]
  change (∫ u : ℝ, (g.profile u - neumannProjection g (Real.exp u) - sameSignSearsInverseLog g u) * φ u) = 0
  have he : (fun u : ℝ => (g.profile u - neumannProjection g (Real.exp u) - sameSignSearsInverseLog g u) * φ u) =
      fun u : ℝ => (g.profile u * φ u - neumannProjection g (Real.exp u) * φ u) - sameSignSearsInverseLog g u * φ u :=
    funext (fun u => by ring)
  have hsub := integral_sub (hG.sub hNP) hI
  have hsub' := integral_sub hG hNP
  simp only [Pi.sub_apply] at hsub hsub'
  rw [he, hsub, hsub']
  change (∫ u : ℝ, g.profile u * φ u) =
    (∫ u : ℝ, neumannProjection g (Real.exp u) * φ u) + ∫ u : ℝ, sameSignSearsInverseLog g u * φ u at hw
  linear_combination hw

theorem profile_eq_neumann_add_searsInverseLog {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u : ℝ) :
    g.profile u = neumannProjection g (Real.exp u) + sameSignSearsInverseLog g u := by
  have hh := continuous_eq_zero_of_dilatedLogTests (continuous_sameSignSearsResidual g hY)
    (fun h hZ a ha => sameSignSearsResidual_pairing_zero g h hY hZ ha) u
  dsimp only [sameSignSearsResidual] at hh
  linear_combination hh

def sameSignSearsInverse {Y : ℝ} (g : LogTest Y) (x : ℝ) : ℂ :=
  (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignSearsWeight g t * sameSignKernel (t : ℂ) x

lemma sameSignSearsInverseLog_eq {Y : ℝ} (g : LogTest Y) {x : ℝ} (hx : 0 < x) :
    sameSignSearsInverseLog g (Real.log x) = sameSignSearsInverse g x := by
  unfold sameSignSearsInverseLog sameSignSearsInverse
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [sameSignRegularLogKernel_eq ht.ne', Real.exp_log hx]

/-- Genuine native J inversion, including every odd holomorphic order and the complete continuous density. -/
theorem physical_eq_neumann_add_searsInverse {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {x : ℝ} (hx : 0 < x) :
    g.physical x = neumannProjection g x + sameSignSearsInverse g x := by
  have hh := profile_eq_neumann_add_searsInverseLog g hY (Real.log x)
  rw [Real.exp_log hx, sameSignSearsInverseLog_eq g hx] at hh
  simpa only [LogTest.physical, ite_eq_left hx] using hh

end

end Erdos287.KuznetsovRadial
