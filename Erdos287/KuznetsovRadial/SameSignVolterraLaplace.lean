import Erdos287.KuznetsovRadial.SameSignVolterraSourceBounds
import Erdos287.KuznetsovRadial.SameSignLaplaceJ0

/-! The concrete inverse source has its actual radial Laplace kernel, with full Fubini. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def hankelLaplaceJoint (H : ℝ → ℂ) (a : ℝ) (qp : ℝ × ℝ) : ℂ :=
  ((Real.exp (-a * qp.2) : ℂ) * nativeJNat 0 (((qp.1 * qp.2 : ℝ) : ℂ))) * ((qp.1 : ℂ) * H qp.1)

lemma integrable_hankelLaplaceJoint {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    Integrable (hankelLaplaceJoint H a)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc : Continuous (hankelLaplaceJoint H a) := by unfold hankelLaplaceJoint; fun_prop
  have he := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  apply (hi.norm.mul_prod he).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun qp => by
    change ‖hankelLaplaceJoint H a qp‖ ≤ ‖(qp.1 : ℂ) * H qp.1‖ * Real.exp (-a * qp.2)
    rw [hankelLaplaceJoint, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_pos _).le (norm_nativeJNat_zero_real_le_one (qp.1 * qp.2)))
        (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- Native radial Fourier inversion and actual J₀ Laplace integration give the precise kernel. -/
theorem integral_radialInverseSource_laplace {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    (∫ p : ℝ in Ioi 0, (Real.exp (-a * p) : ℂ) * (radialInverseSource H p / (p : ℂ))) =
      ∫ q : ℝ in Ioi 0, ((1 / Real.sqrt (a ^ 2 + q ^ 2) : ℝ) : ℂ) * ((q : ℂ) * H q) := by
  have hj := integrable_hankelLaplaceJoint hH hi ha
  calc
    _ = ∫ p : ℝ in Ioi 0, ∫ q : ℝ in Ioi 0, hankelLaplaceJoint H a (q, p) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro p hp
      dsimp only [radialInverseSource]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
      simp only [hankelLaplaceJoint, mul_assoc]
      rw [integral_const_mul]
    _ = ∫ q : ℝ in Ioi 0, ∫ p : ℝ in Ioi 0, hankelLaplaceJoint H a (q, p) :=
      integral_integral_swap (f := fun p q : ℝ => hankelLaplaceJoint H a (q, p)) hj.swap
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      dsimp only [hankelLaplaceJoint]
      rw [integral_mul_const, integral_laplace_nativeJNat_zero ha q]

def sameSignVolterraLaplace {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) : ℂ :=
  ∫ p : ℝ in Ioi 0, (Real.exp (-a * p) : ℂ) * (sameSignVolterraSource g hY p / (p : ℂ))

theorem sameSignVolterraLaplace_eq_hankelKernel {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 0 < a) :
    sameSignVolterraLaplace g hY a = ∫ q : ℝ in Ioi 0,
      ((1 / Real.sqrt (a ^ 2 + q ^ 2) : ℝ) : ℂ) * ((q : ℂ) * shiftedHankelSource g q) := by
  simp only [sameSignVolterraLaplace, sameSignVolterraSource_eq_radialInverseSource]
  exact integral_radialInverseSource_laplace (continuous_shiftedHankelSource g hY)
    (integrable_shiftedHankelSource_weight g hY) ha

end

end Erdos287.KuznetsovRadial
