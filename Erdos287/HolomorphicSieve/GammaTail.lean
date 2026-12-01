module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Group.Integral

/-! A concrete incomplete Gamma lower bound for the holomorphic sieve. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set

def powerExp (m : ℕ) (x : ℝ) : ℝ := x ^ m * Real.exp (-x)

lemma powerExp_integrable (m : ℕ) : IntegrableOn (powerExp m) (Ioi (0 : ℝ)) := by
  change Integrable (fun x : ℝ => x ^ m * Real.exp (-x)) (volume.restrict (Ioi (0 : ℝ)))
  have hh := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  change Integrable (fun x : ℝ => Real.exp (-x) * x ^ ((m : ℝ) + 1 - 1))
    (volume.restrict (Ioi (0 : ℝ))) at hh
  simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using hh

lemma powerExp_integral (m : ℕ) : (∫ x in Ioi (0 : ℝ), powerExp m x) = m.factorial := by
  rw [← Real.Gamma_nat_eq_factorial m, Real.Gamma_eq_integral (by positivity : (0 : ℝ) < m + 1)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [powerExp, add_sub_cancel_right, Real.rpow_natCast, mul_comm]

lemma powerExp_tail_one (m : ℕ) :
    Real.exp (-1) * m.factorial ≤ ∫ x in Ioi (1 : ℝ), powerExp m x := by
  have hi : IntegrableOn (powerExp m) (Ioi (1 : ℝ)) :=
    (powerExp_integrable m).mono_set (Ioi_subset_Ioi (by norm_num))
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).restrict_preimage
    (s := Ioi (1 : ℝ)) measurableSet_Ioi
  have hpre : (fun x : ℝ => x + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro hx <;> linarith
  rw [hpre] at hmp
  have hemb : MeasurableEmbedding (fun x : ℝ => x + 1) := (Homeomorph.addRight (1 : ℝ)).measurableEmbedding
  have his : IntegrableOn (fun x : ℝ => powerExp m (x + 1)) (Ioi (0 : ℝ)) :=
    (hmp.integrable_comp_emb hemb).mpr hi
  have heq := hmp.integral_comp hemb (powerExp m)
  rw [← heq, ← powerExp_integral m, ← integral_const_mul]
  apply integral_mono_ae ((powerExp_integrable m).const_mul _) his
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  unfold powerExp
  have he : Real.exp (-(x + 1)) = Real.exp (-1) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hp : x ^ m ≤ (x + 1) ^ m := pow_le_pow_left₀ hx.le (by linarith) m
  convert mul_le_mul_of_nonneg_right hp
    (mul_nonneg (Real.exp_pos (-1)).le (Real.exp_pos (-x)).le) using 1; ring

lemma scaled_powerExp_integrable (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (Ici b) := by
  have his : IntegrableOn (fun y : ℝ => powerExp m (a * y)) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff (powerExp m) 0 ha).mpr (by simpa using powerExp_integrable m)
  have hi : IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (Ioi (0 : ℝ)) := by
    change Integrable (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (volume.restrict (Ioi (0 : ℝ)))
    convert his.const_mul (a ^ m)⁻¹ using 1
    funext y
    simp only [powerExp, mul_pow]
    field_simp
  exact hi.mono_set (fun y hy => hb.trans_le hy)

lemma scaled_powerExp_tail_lower (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ≤ 1) :
    Real.exp (-1) * m.factorial / a ^ (m + 1) ≤
      ∫ y in Ici b, y ^ m * Real.exp (-(a * y)) := by
  have his : IntegrableOn (powerExp m) (Ioi (a * b)) :=
    (powerExp_integrable m).mono_set (Ioi_subset_Ioi (mul_pos ha hb).le)
  have htail : Real.exp (-1) * m.factorial ≤ ∫ x in Ioi (a * b), powerExp m x := by
    apply (powerExp_tail_one m).trans
    apply setIntegral_mono_set his
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (pow_nonneg ((mul_pos ha hb).trans hx).le _) (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall (Ioi_subset_Ioi hab)
  have heq : (∫ y in Ici b, y ^ m * Real.exp (-(a * y))) =
      (a ^ (m + 1))⁻¹ * ∫ x in Ioi (a * b), powerExp m x := by
    rw [integral_Ici_eq_integral_Ioi]
    calc
      _ = (a ^ m)⁻¹ * ∫ y in Ioi b, powerExp m (a * y) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        simp only [powerExp, mul_pow]
        field_simp
      _ = _ := by
        rw [integral_comp_mul_left_Ioi (powerExp m) b ha, smul_eq_mul, pow_succ]
        ring
  rw [heq, div_eq_mul_inv]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr (pow_nonneg ha.le _))

end

end Erdos287.HolomorphicSieve
