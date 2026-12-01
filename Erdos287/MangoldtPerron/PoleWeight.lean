import Erdos287.Perron.BoxContinuity
import Erdos287.Perron.Kernel

/-! The compact pole weight and its actual multiplicative endpoint averages. -/

noncomputable section

open Real MeasureTheory Set Filter Topology Complex

namespace Erdos287.MangoldtPerron

/-- The real multiplier of one endpoint average at exponent one. -/
def boxFactor (h : ℝ) : ℝ := ∫ u in Ioc (0 : ℝ) 1, Real.exp (h * u)

def poleWeight (h : ℝ) : ℕ → ℝ → ℝ
  | 0, y => max (y⁻¹ - 1) 0
  | m + 1, y => ∫ u in Ioc (0 : ℝ) 1, poleWeight h m (y * Real.exp (-h * u))

lemma measurable_poleWeight (h : ℝ) (m : ℕ) : Measurable (poleWeight h m) := by
  induction m with
  | zero => dsimp [poleWeight]; fun_prop
  | succ m ih =>
    have hf : Measurable (fun p : ℝ × ℝ ↦ poleWeight h m (p.1 * Real.exp (-h * p.2))) :=
      ih.comp (by fun_prop)
    exact (hf.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable

lemma poleWeight_nonneg (h : ℝ) (m : ℕ) (y : ℝ) : 0 ≤ poleWeight h m y := by
  induction m generalizing y with
  | zero => exact le_max_right _ _
  | succ m ih => exact integral_nonneg fun u ↦ ih _

lemma poleWeight_le_inv {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    poleWeight h m y ≤ Real.exp (m * h) / y := by
  induction m generalizing y with
  | zero =>
    simp only [poleWeight, Nat.cast_zero, zero_mul, Real.exp_zero, one_div]
    exact max_le (by linarith) (inv_nonneg.mpr hy.le)
  | succ m ih =>
    have hup (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
        poleWeight h m (y * Real.exp (-h * u)) ≤ Real.exp ((m + 1 : ℕ) * h) / y := by
      apply (ih (mul_pos hy (Real.exp_pos _))).trans
      have heq : Real.exp (m * h) / (y * Real.exp (-h * u)) =
          Real.exp (m * h + h * u) / y := by
        rw [Real.exp_add, neg_mul, Real.exp_neg]
        field_simp
      rw [heq]
      apply div_le_div_of_nonneg_right _ hy.le
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [hu.2]
    have hmeas : Measurable (fun u : ℝ ↦ poleWeight h m (y * Real.exp (-h * u))) :=
      (measurable_poleWeight h m).comp (by fun_prop)
    have hint : IntegrableOn (fun u : ℝ ↦ poleWeight h m (y * Real.exp (-h * u))) (Ioc 0 1) := by
      apply (integrable_const (Real.exp ((m + 1 : ℕ) * h) / y)).mono' hmeas.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (poleWeight_nonneg h m _)]
      exact hup u hu
    change (∫ u in Ioc (0 : ℝ) 1, poleWeight h m (y * Real.exp (-h * u))) ≤ _
    calc _ ≤ ∫ _u in Ioc (0 : ℝ) 1, Real.exp ((m + 1 : ℕ) * h) / y :=
           integral_mono_ae hint (integrable_const _) (ae_restrict_of_forall_mem measurableSet_Ioc hup)
         _ = _ := by simp

lemma poleWeight_eq_zero {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {y : ℝ}
    (hy : Real.exp (m * h) < y) : poleWeight h m y = 0 := by
  induction m generalizing y with
  | zero =>
    have hy1 : 1 < y := by simpa using hy
    have hinv : y⁻¹ ≤ 1 := by simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hy1.le)
    exact max_eq_right (by linarith)
  | succ m ih =>
    change (∫ u in Ioc (0 : ℝ) 1, poleWeight h m (y * Real.exp (-h * u))) = 0
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    apply ih
    have hypos : 0 < y := (Real.exp_pos _).trans hy
    have hlog : (m + 1 : ℕ) * h < Real.log y := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hy
    rw [← Real.exp_log hypos, ← Real.exp_add, Real.exp_lt_exp]
    push_cast at hlog ⊢
    nlinarith [hu.2]

lemma boxFactor_mem {h : ℝ} (hh : 0 ≤ h) : boxFactor h ∈ Icc (1 : ℝ) (Real.exp h) := by
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (h * u)) (Ioc 0 1) := (by fun_prop : Continuous _).integrableOn_Ioc
  constructor
  · calc (1 : ℝ) = ∫ _u in Ioc (0 : ℝ) 1, (1 : ℝ) := by simp
         _ ≤ boxFactor h := integral_mono_ae (integrable_const 1) hint
           (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ Real.one_le_exp (mul_nonneg hh (le_of_lt hu.1)))
  · calc boxFactor h ≤ ∫ _u in Ioc (0 : ℝ) 1, Real.exp h :=
           integral_mono_ae hint (integrable_const _) (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
             Real.exp_le_exp.mpr (by nlinarith [hu.2]))
         _ = Real.exp h := by simp

lemma ofReal_boxFactor {h : ℝ} (hh : 0 < h) : (boxFactor h : ℂ) = Perron.boxKernel h 1 := by
  unfold boxFactor
  rw [← integral_complex_ofReal, Perron.boxKernel_eq_integral hh.ne' one_ne_zero,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  simp [Complex.ofReal_exp]

lemma poleWeight_eq_of_le_one {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    poleWeight h m y = boxFactor h ^ m / y - 1 := by
  induction m generalizing y with
  | zero =>
    have hinv : 1 ≤ y⁻¹ := by simpa using (one_div_le_one_div_of_le hy hy1)
    simp only [poleWeight, pow_zero, one_div, max_eq_left (by linarith : (0 : ℝ) ≤ y⁻¹ - 1)]
  | succ m ih =>
    have heq : (∫ u in Ioc (0 : ℝ) 1, poleWeight h m (y * Real.exp (-h * u))) =
        ∫ u in Ioc (0 : ℝ) 1, (boxFactor h ^ m / y) * Real.exp (h * u) - 1 := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      dsimp only
      have he : Real.exp (-h * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
      rw [ih (mul_pos hy (Real.exp_pos _)) ((mul_le_mul_of_nonneg_left he hy.le).trans (by simpa using hy1))]
      rw [neg_mul, Real.exp_neg]
      field_simp
    change (∫ u in Ioc (0 : ℝ) 1, poleWeight h m (y * Real.exp (-h * u))) = _
    rw [heq, integral_sub ((by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (h * u))).integrableOn_Ioc.const_mul _)
      (integrable_const 1), integral_const_mul]
    have hOne : (∫ _u in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
    rw [hOne]
    rw [← boxFactor, pow_succ]
    field_simp

end Erdos287.MangoldtPerron
