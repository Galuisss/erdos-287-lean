import Erdos287.KuznetsovRadial.SameSignSeparation
import Erdos287.KuznetsovRadial.SameSignKernelReality
import Erdos287.BesselSeries.GlobalKernelBound

/-! The actual logarithmic inverse J kernel and its joint measurability and slab bounds. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def sameSignRegularLogKernel (t u : ℝ) : ℂ :=
  (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * (t : ℂ)) *
    ((Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u) -
      Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u)) / (2 * Complex.I))

lemma sameSignRegularLogKernel_eq {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    sameSignRegularLogKernel t u = sameSignKernel (t : ℂ) (Real.exp u) := by
  rw [sameSignKernel, ite_eq_right (Complex.ofReal_ne_zero.mpr ht)]
  rfl

lemma sameSignRegularLogKernel_zero (u : ℝ) : sameSignRegularLogKernel 0 u = 0 := by
  simp only [sameSignRegularLogKernel, Complex.ofReal_zero, mul_zero, Complex.sinh_zero, div_zero, zero_mul]

lemma continuous_sameSignRegularLogKernel (t : ℝ) : Continuous (sameSignRegularLogKernel t) := by
  unfold sameSignRegularLogKernel
  exact continuous_const.mul (((continuous_besselJ_exp (2 * Complex.I * (t : ℂ))).sub
    (continuous_besselJ_exp (-2 * Complex.I * (t : ℂ)))).div_const _)

lemma measurable_sameSignRegularLogKernel (u : ℝ) : Measurable (fun t : ℝ => sameSignRegularLogKernel t u) := by
  have hJ : Continuous (fun z : ℂ => Complex.besselJ z (Real.exp u)) :=
    (differentiable_nativeJ_order_pos (Real.exp_pos u)).continuous
  have hp : Continuous (fun t : ℝ => Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u)) := hJ.comp (by fun_prop)
  have hm : Continuous (fun t : ℝ => Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u)) := hJ.comp (by fun_prop)
  have hden : Continuous (fun t : ℝ => Complex.sinh ((Real.pi : ℂ) * (t : ℂ))) := by fun_prop
  unfold sameSignRegularLogKernel
  exact (measurable_const.div hden.measurable).mul
    ((hp.sub hm).measurable.div measurable_const)

lemma measurable_sameSignRegularLogKernel_joint :
    Measurable (fun p : ℝ × ℝ => sameSignRegularLogKernel p.1 p.2) := by
  have hh : Measurable (Function.uncurry (fun u t : ℝ => sameSignRegularLogKernel t u)) :=
    measurable_uncurry_of_continuous_of_measurable
    (u := fun u t : ℝ => sameSignRegularLogKernel t u)
    continuous_sameSignRegularLogKernel measurable_sameSignRegularLogKernel
  have he : (fun p : ℝ × ℝ => sameSignRegularLogKernel p.1 p.2) =
      Function.uncurry (fun u t : ℝ => sameSignRegularLogKernel t u) ∘ Prod.swap := rfl
  rw [he]
  exact hh.comp (measurable_swap : Measurable (Prod.swap : ℝ × ℝ → ℝ × ℝ))

theorem norm_sameSignRegularLogKernel_slab {A B u : ℝ} (hu : u ∈ Icc A B) (t : ℝ) :
    ‖sameSignRegularLogKernel t u‖ ≤ sameSignKernelSlabBudget (Real.exp A) (Real.exp B) := by
  by_cases ht : t = 0
  · rw [ht, sameSignRegularLogKernel_zero, norm_zero]
    exact sameSignKernelSlabBudget_nonneg _ _
  · rw [sameSignRegularLogKernel_eq ht]
    exact norm_sameSignKernel_slab (Real.exp_pos A)
      ⟨Real.exp_le_exp.mpr hu.1, Real.exp_le_exp.mpr hu.2⟩ t

def sameSignSearsWeight {Y : ℝ} (g : LogTest Y) (t : ℝ) : ℂ :=
  ((t * Real.tanh (Real.pi * t) : ℝ) : ℂ) * sameSignTransform g.physical (t : ℂ)

lemma continuous_sameSignSearsWeight {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (sameSignSearsWeight g) := by
  have hT : Continuous (fun t : ℝ => Real.tanh (Real.pi * t)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  exact (Complex.continuous_ofReal.comp (continuous_id.mul hT)).mul (continuous_sameSignTransform_real g hY)

theorem integrable_sameSignSearsWeight {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Integrable (sameSignSearsWeight g) := by
  have hT : Continuous (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  have hi := (integrable_mul_sameSignTransform_real g hY).mul_bdd hT.aestronglyMeasurable
    (Eventually.of_forall (fun t => by simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_tanh_le_one (Real.pi * t)))
  exact hi.congr (Eventually.of_forall (fun t => by dsimp only [sameSignSearsWeight]; push_cast; ring))

def sameSignSearsInverseLog {Y : ℝ} (g : LogTest Y) (u : ℝ) : ℂ :=
  (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignSearsWeight g t * sameSignRegularLogKernel t u

end

end Erdos287.KuznetsovRadial
