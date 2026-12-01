import Erdos287.KuznetsovRadial.SameSignHeatGreen
import Erdos287.KuznetsovRadial.SameSignQuadrants
import Erdos287.LogTanhFourier.Expansion

/-! The actual same-sign high Hankel energy is a full real log-tanh convolution pairing. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def cosineHeatDerivativeBudget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℝ :=
  2 * (SchwartzMap.seminorm ℂ 2 0) (physicalCosineDerivativeSchwartz g hY)

lemma norm_cosineHeatDerivative_le_budget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (u : ℝ) :
    ‖cosineHeatDerivative g u‖ ≤ cosineHeatDerivativeBudget g hY := by
  apply (norm_cosineHeatDerivative_le g hY u).trans
  have hB : 0 ≤ cosineHeatDerivativeBudget g hY := mul_nonneg (by norm_num) (apply_nonneg _ _)
  calc
    _ ≤ cosineHeatDerivativeBudget g hY * 1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))) hB
    _ = _ := mul_one _

def heatConvolutionKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (p : ℝ × ℝ) : ℂ :=
  (logTanhKernel (p.1 - p.2) : ℂ) * (cosineHeatDerivative g p.1 * conj (cosineHeatDerivative h p.2))

lemma heatConvolutionKernel_eq_swap {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (p : ℝ × ℝ) :
    heatConvolutionKernel g h p =
      convolutionPairKernel (fun u : ℝ => (logTanhKernel u : ℂ))
        (cosineHeatDerivative g) (cosineHeatDerivative h) p.swap := by
  rcases p with ⟨u, v⟩
  dsimp only [heatConvolutionKernel, convolutionPairKernel, Prod.swap_prod_mk]
  rw [show v - u = -(u - v) by ring, logTanhKernel_neg]
  ring

theorem integrable_heatConvolutionKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) : Integrable (heatConvolutionKernel g h) (volume.prod volume) := by
  have hi := (integrable_convolutionPairKernel integrable_logTanhKernel.ofReal
    (integrable_cosineHeatDerivative g hY) (continuous_cosineHeatDerivative h hZ).aestronglyMeasurable
    (norm_cosineHeatDerivative_le_budget h hZ)).swap
  exact hi.congr (Eventually.of_forall (fun p => (heatConvolutionKernel_eq_swap g h p).symm))

lemma integrable_heatConvolutionKernel_fiber {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hZ : 0 < Z) (u : ℝ) : Integrable (fun v : ℝ => heatConvolutionKernel g h (u, v)) := by
  have hk : Integrable (fun v : ℝ => (logTanhKernel (u - v) : ℂ)) :=
    (integrable_logTanhKernel.ofReal : Integrable (fun v : ℝ => (logTanhKernel v : ℂ))).comp_sub_left u
  have hc : AEStronglyMeasurable (fun v : ℝ => conj (cosineHeatDerivative h v)) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (continuous_cosineHeatDerivative h hZ).aestronglyMeasurable
  have hi := (hk.mul_bdd hc (Eventually.of_forall (fun v => by
    rw [Complex.norm_conj]
    exact norm_cosineHeatDerivative_le_budget h hZ v))).const_mul (cosineHeatDerivative g u)
  apply hi.congr
  exact Eventually.of_forall (fun v => by dsimp only [heatConvolutionKernel]; ring)

lemma heatConvolutionKernel_quadrants {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (u v : ℝ) :
    (heatConvolutionKernel g h (u, v) + heatConvolutionKernel g h (u, -v)) +
      (heatConvolutionKernel g h (-u, v) + heatConvolutionKernel g h (-u, -v)) =
        (-2 : ℂ) * heatLogTanhDifferenceKernel g h (u, v) := by
  simp only [heatConvolutionKernel, heatLogTanhDifferenceKernel, cosineHeatDerivative_neg,
    map_neg, sub_neg_eq_add]
  rw [show -u - v = -(u + v) by ring, show -u + v = -(u - v) by ring,
    logTanhKernel_neg, logTanhKernel_neg, Complex.ofReal_sub]
  ring

theorem integral_heatConvolutionKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    (∫ p : ℝ × ℝ, heatConvolutionKernel g h p ∂volume.prod volume) =
      (-2 : ℂ) * ∫ p : ℝ × ℝ, heatLogTanhDifferenceKernel g h p
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [integral_eq_positive_quadrants (integrable_heatConvolutionKernel g h hY hZ)
    (integrable_heatConvolutionKernel_fiber g h hZ)]
  simp_rw [heatConvolutionKernel_quadrants]
  simp_rw [integral_const_mul]
  rw [← integral_prod _ (integrable_heatLogTanhDifferenceKernel g h hY hZ)]

/-- The actual high Hankel pairing has the full real log-tanh convolution normalization. -/
theorem highHankelEnergy_eq_convolution {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    highHankelEnergy g h = -(1 / Real.pi ^ 2 : ℂ) *
      ∫ p : ℝ × ℝ, heatConvolutionKernel g h p ∂volume.prod volume := by
  rw [integral_heatConvolutionKernel g h hY hZ, highHankelEnergy_eq_heatLogTanhDifference g h hY hZ]
  ring

end

end Erdos287.KuznetsovRadial
