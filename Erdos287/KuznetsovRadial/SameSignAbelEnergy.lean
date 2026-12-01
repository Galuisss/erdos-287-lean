import Erdos287.KuznetsovRadial.SameSignAbelBounds
import Erdos287.KuznetsovRadial.SameSignHyperbolicGreen

/-! Absolute convergence for the actual singular Abel energy kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def schwartzAbelKernel (F : SchwartzMap ℝ ℂ) (q s : ℝ) : ℂ :=
  (1 / Real.sqrt (s ^ 2 - q ^ 2)) • F s

lemma schwartzAbelKernel_change (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 0 < q) :
    (fun s : ℝ => (s / abelSquareRadius q s) • ((1 / s) • F s))
      =ᵐ[volume.restrict (Ioi q)] schwartzAbelKernel F q := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [smul_smul]
  change ((s / abelSquareRadius q s) * (1 / s)) • F s = (1 / abelSquareRadius q s) • F s
  congr 1
  field_simp [(hq.trans hs).ne', (abelSquareRadius_pos hq hs).ne']

theorem integrable_schwartzAbelKernel (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    IntegrableOn (schwartzAbelKernel F q) (Ioi q) := by
  have hh := (integrable_abelSquareRadius_iff (lt_of_lt_of_le zero_lt_one hq)
    (fun s : ℝ => (1 / s) • F s)).mp (integrable_schwartzAbelRow F hq).integrableOn
  exact hh.congr (schwartzAbelKernel_change F (lt_of_lt_of_le zero_lt_one hq))

theorem integral_schwartzAbelRow_positive (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 0 < q) :
    (∫ t : ℝ in Ioi 0, schwartzAbelRow F q t) = ∫ s : ℝ in Ioi q, schwartzAbelKernel F q s := by
  calc
    _ = ∫ s : ℝ in Ioi q, (s / abelSquareRadius q s) • ((1 / s) • F s) :=
      integral_abelSquareRadius hq (fun s : ℝ => (1 / s) • F s)
    _ = _ := integral_congr_ae (schwartzAbelKernel_change F hq)

theorem integral_norm_schwartzAbelKernel (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 0 < q) :
    (∫ s : ℝ in Ioi q, ‖schwartzAbelKernel F q s‖) =
      ∫ t : ℝ in Ioi 0, ‖schwartzAbelRow F q t‖ := by
  have hh := integral_abelSquareRadius hq (fun s : ℝ => (1 / s) * ‖F s‖)
  have heL : (∫ t : ℝ in Ioi 0, ‖schwartzAbelRow F q t‖) =
      ∫ t : ℝ in Ioi 0, (1 / Real.sqrt (q ^ 2 + t ^ 2)) * ‖F (Real.sqrt (q ^ 2 + t ^ 2))‖ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [schwartzAbelRow]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [heL, hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [schwartzAbelKernel]
  rw [norm_smul, Real.norm_eq_abs]
  change |1 / abelSquareRadius q s| * ‖F s‖ = _
  rw [abs_of_pos (one_div_pos.mpr (abelSquareRadius_pos hq hs))]
  change (1 / abelSquareRadius q s) * ‖F s‖ = (s / abelSquareRadius q s) * ((1 / s) * ‖F s‖)
  field_simp [(hq.trans hs).ne', (abelSquareRadius_pos hq hs).ne']

theorem integral_norm_schwartzAbelKernel_le (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ s : ℝ in Ioi q, ‖schwartzAbelKernel F q s‖) ≤ schwartzAbelBudget F / q ^ 3 := by
  rw [integral_norm_schwartzAbelKernel F (lt_of_lt_of_le zero_lt_one hq)]
  exact (setIntegral_le_integral (integrable_schwartzAbelRow F hq).norm
    (Eventually.of_forall (fun t => norm_nonneg _))).trans (integral_norm_schwartzAbelRow_le F hq)

def schwartzAbelIndicator (F : SchwartzMap ℝ ℂ) (q s : ℝ) : ℂ :=
  (Ioi q).indicator (schwartzAbelKernel F q) s

lemma measurable_schwartzAbelIndicator (F : SchwartzMap ℝ ℂ) :
    Measurable (fun p : ℝ × ℝ => schwartzAbelIndicator F p.1 p.2) := by
  change Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then schwartzAbelKernel F p.1 p.2 else 0)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    ((measurable_const.div (Real.continuous_sqrt.measurable.comp (measurable_snd.pow_const 2 |>.sub
      (measurable_fst.pow_const 2)))).smul (F.continuous.measurable.comp measurable_snd)) measurable_const

theorem integrable_schwartzAbelIndicator (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (schwartzAbelIndicator F q) :=
  (integrable_schwartzAbelKernel F hq).integrable_indicator measurableSet_Ioi

def schwartzAbelEnergyKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  (p.1 : ℂ) * (schwartzAbelIndicator F p.1 p.2.1 * conj (schwartzAbelIndicator G p.1 p.2.2))

lemma schwartzAbelEnergyKernel_measurable (F G : SchwartzMap ℝ ℂ) :
    Measurable (schwartzAbelEnergyKernel F G) := by
  exact (Complex.measurable_ofReal.comp measurable_fst).mul
    (((measurable_schwartzAbelIndicator F).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp ((measurable_schwartzAbelIndicator G).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))

lemma integrable_schwartzAbelEnergyKernel_fiber (F G : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun p : ℝ × ℝ => schwartzAbelEnergyKernel F G (q, p)) (volume.prod volume) := by
  have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_schwartzAbelIndicator G hq)
  change Integrable (fun t : ℝ => Complex.conjCLE (schwartzAbelIndicator G q t)) at hc
  simp only [Complex.conjCLE_apply] at hc
  exact ((integrable_schwartzAbelIndicator F hq).mul_prod hc).const_mul (q : ℂ)

lemma integral_norm_schwartzAbelEnergyKernel_fiber (F G : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ p : ℝ × ℝ, ‖schwartzAbelEnergyKernel F G (q, p)‖ ∂volume.prod volume) =
      q * ((∫ s : ℝ in Ioi q, ‖schwartzAbelKernel F q s‖) *
        ∫ t : ℝ in Ioi q, ‖schwartzAbelKernel G q t‖) := by
  simp only [schwartzAbelEnergyKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_of_lt_of_le zero_lt_one hq), Complex.norm_conj]
  rw [integral_const_mul, integral_prod_mul (fun s : ℝ => ‖schwartzAbelIndicator F q s‖)
    (fun t : ℝ => ‖schwartzAbelIndicator G q t‖)]
  simp only [schwartzAbelIndicator, norm_indicator_eq_indicator_norm, integral_indicator measurableSet_Ioi]

theorem integral_norm_schwartzAbelEnergyKernel_fiber_le (F G : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ p : ℝ × ℝ, ‖schwartzAbelEnergyKernel F G (q, p)‖ ∂volume.prod volume) ≤
      (schwartzAbelBudget F * schwartzAbelBudget G) / q ^ 5 := by
  rw [integral_norm_schwartzAbelEnergyKernel_fiber F G hq]
  calc
    _ ≤ q * ((schwartzAbelBudget F / q ^ 3) * (schwartzAbelBudget G / q ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (integral_norm_schwartzAbelKernel_le F hq)
        (integral_norm_schwartzAbelKernel_le G hq) (integral_nonneg (fun _ => norm_nonneg _))
        (div_nonneg (schwartzAbelBudget_nonneg F) (by positivity))) (by positivity)
    _ = _ := by field_simp [(lt_of_lt_of_le zero_lt_one hq).ne'] <;> ring

/-- Joint absolute convergence in all three actual Abel variables. -/
theorem integrable_schwartzAbelEnergyKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzAbelEnergyKernel F G)
      ((volume.restrict (Ioi (1 : ℝ))).prod (volume.prod volume)) := by
  have hm := (schwartzAbelEnergyKernel_measurable F G).aestronglyMeasurable
    (μ := (volume.restrict (Ioi (1 : ℝ))).prod (volume.prod volume))
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact integrable_schwartzAbelEnergyKernel_fiber F G hq.le
  · let C := schwartzAbelBudget F * schwartzAbelBudget G
    have hC : 0 ≤ C := mul_nonneg (schwartzAbelBudget_nonneg F) (schwartzAbelBudget_nonneg G)
    apply (integrable_inv_one_add_sq.integrableOn.const_mul (2 * C)).mono'
      hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hpow : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ hq.le (by omega)
    have hpow' : 1 ≤ q ^ 5 := one_le_pow₀ hq.le
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun p => norm_nonneg _))]
    apply (integral_norm_schwartzAbelEnergyKernel_fiber_le F G hq.le).trans
    change C / q ^ 5 ≤ (2 * C) * (1 + q ^ 2)⁻¹
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (pow_pos hq0 5) (by positivity)).mpr
    nlinarith [mul_nonneg hC (show 0 ≤ 2 * q ^ 5 - (1 + q ^ 2) by linarith)]

lemma integral_schwartzAbelEnergyKernel_fiber (F G : SchwartzMap ℝ ℂ) (q : ℝ) :
    (∫ p : ℝ × ℝ, schwartzAbelEnergyKernel F G (q, p) ∂volume.prod volume) =
      (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
        conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)) := by
  rw [show (fun p : ℝ × ℝ => schwartzAbelEnergyKernel F G (q, p)) =
    fun p => (q : ℂ) * (schwartzAbelIndicator F q p.1 * conj (schwartzAbelIndicator G q p.2)) from rfl]
  rw [integral_const_mul, integral_prod_mul (schwartzAbelIndicator F q)
    (fun t : ℝ => conj (schwartzAbelIndicator G q t)), integral_conj]
  simp only [schwartzAbelIndicator, integral_indicator measurableSet_Ioi]

theorem integral_schwartzAbelEnergyKernel (F G : SchwartzMap ℝ ℂ) :
    (∫ p : ℝ × (ℝ × ℝ), schwartzAbelEnergyKernel F G p
      ∂(volume.restrict (Ioi (1 : ℝ))).prod (volume.prod volume)) =
      ∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
        conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t)) := by
  rw [integral_prod _ (integrable_schwartzAbelEnergyKernel F G)]
  simp_rw [integral_schwartzAbelEnergyKernel_fiber]

end

end Erdos287.KuznetsovRadial
