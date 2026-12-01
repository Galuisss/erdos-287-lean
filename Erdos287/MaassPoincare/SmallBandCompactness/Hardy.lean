module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sharp square completion behind the bottom `1/4` of a hyperbolic cusp. -/
lemma hardy_square_identity (u v : E) {y : ℝ} (hy : y ≠ 0) :
    ‖v - (1 / (2 * y)) • u‖ ^ 2 =
      ‖v‖ ^ 2 - (1 / 4) * (‖u‖ ^ 2 / y ^ 2) -
        (1 / 2) * ((2 * inner ℝ u v * y - ‖u‖ ^ 2) / y ^ 2) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm v u]
  field_simp
  ring

/-- Sharp Hardy inequality on a finite positive-height interval, with both true boundary terms. -/
theorem hardy_interval {f f' : ℝ → E} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hder : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y) :
    (1 / 4) * (∫ y in a..b, ‖f y‖ ^ 2 / y ^ 2) + ‖f b‖ ^ 2 / (2 * b) -
      ‖f a‖ ^ 2 / (2 * a) ≤ ∫ y in a..b, ‖f' y‖ ^ 2 := by
  let G : ℝ → ℝ := fun y => (2 * inner ℝ (f y) (f' y) * y - ‖f y‖ ^ 2) / y ^ 2
  have hpos {y : ℝ} (hy : y ∈ Icc a b) : 0 < y := ha.trans_le hy.1
  have hid : ContinuousOn (fun y : ℝ => y) (Icc a b) := continuousOn_id
  have hden : ∀ y ∈ Icc a b, y ^ 2 ≠ 0 := fun y hy => pow_ne_zero _ (hpos hy).ne'
  have hmass : IntervalIntegrable (fun y => ‖f y‖ ^ 2 / y ^ 2) volume a b :=
    ((hf.norm.pow 2).div (hid.pow 2) hden).intervalIntegrable_of_Icc hab
  have henergy : IntervalIntegrable (fun y => ‖f' y‖ ^ 2) volume a b :=
    (hf'.norm.pow 2).intervalIntegrable_of_Icc hab
  have hG : IntervalIntegrable G volume a b :=
    (((((hf.inner hf').const_mul 2).mul hid).sub (hf.norm.pow 2)).div
      (hid.pow 2) hden).intervalIntegrable_of_Icc hab
  have hFTC : (∫ y in a..b, G y) = ‖f b‖ ^ 2 / b - ‖f a‖ ^ 2 / a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hf.norm.pow 2 |>.div hid (fun y hy => (hpos hy).ne')) _ hG
    intro y hy
    convert! (hder y ⟨hy.1.le, hy.2.le⟩).norm_sq.div (hasDerivAt_id y)
      (hpos ⟨hy.1.le, hy.2.le⟩).ne' using 1
    simp only [G, id_eq, mul_one]
  have hn : 0 ≤ ∫ y in a..b,
      ‖f' y‖ ^ 2 - (1 / 4) * (‖f y‖ ^ 2 / y ^ 2) - (1 / 2) * G y := by
    apply intervalIntegral.integral_nonneg_of_forall hab
    intro y
    by_cases hy : y = 0
    · simp [G, hy]
    · rw [← hardy_square_identity (f y) (f' y) hy]
      exact sq_nonneg _
  rw [intervalIntegral.integral_sub (henergy.sub (hmass.const_mul _)) (hG.const_mul _),
    intervalIntegral.integral_sub henergy (hmass.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC] at hn
  have hboundary (t : ℝ) (q : ℝ) : q / (2 * t) = (1 / 2) * (q / t) := by ring
  rw [hboundary, hboundary]
  linarith

/-- A lower endpoint zero removes the sole adverse boundary term. -/
theorem hardy_interval_of_zero {f f' : ℝ → E} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hder : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y) (hzero : f a = 0) :
    (1 / 4) * (∫ y in a..b, ‖f y‖ ^ 2 / y ^ 2) ≤
      ∫ y in a..b, ‖f' y‖ ^ 2 := by
  have h := hardy_interval ha hab hf hf' hder
  rw [hzero, norm_zero, zero_pow (by decide), zero_div, sub_zero] at h
  have hb : 0 < b := ha.trans_le hab
  have hbnd : 0 ≤ ‖f b‖ ^ 2 / (2 * b) := by positivity
  linarith

/-- The full half-line Hardy estimate. No vanishing or mean-zero condition is imposed on `f`. -/
theorem hardy_tail {f f' : ℝ → E} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Ici a)) (hf' : ContinuousOn f' (Ici a))
    (hder : ∀ y ∈ Ici a, HasDerivAt f (f' y) y)
    (hmass : IntegrableOn (fun y => ‖f y‖ ^ 2 / y ^ 2) (Ici a))
    (henergy : IntegrableOn (fun y => ‖f' y‖ ^ 2) (Ici a)) :
    (1 / 4) * (∫ y in Ici a, ‖f y‖ ^ 2 / y ^ 2) - ‖f a‖ ^ 2 / (2 * a) ≤
      ∫ y in Ici a, ‖f' y‖ ^ 2 := by
  have hm := intervalIntegral_tendsto_integral_Ioi a
    (hmass.mono_set Ioi_subset_Ici_self) Filter.tendsto_id
  have he := intervalIntegral_tendsto_integral_Ioi a
    (henergy.mono_set Ioi_subset_Ici_self) Filter.tendsto_id
  rw [← integral_Ici_eq_integral_Ioi] at hm he
  apply le_of_tendsto_of_tendsto ((hm.const_mul (1 / 4)).sub_const _) he
  filter_upwards [Filter.eventually_ge_atTop a] with b hab
  change (1 / 4) * (∫ y in a..b, ‖f y‖ ^ 2 / y ^ 2) -
    ‖f a‖ ^ 2 / (2 * a) ≤ ∫ y in a..b, ‖f' y‖ ^ 2
  have hsub : Icc a b ⊆ Ici a := fun _ hy => hy.1
  have hh := hardy_interval ha hab (hf.mono hsub) (hf'.mono hsub)
    (fun y hy => hder y (hsub hy))
  have hb : 0 < b := ha.trans_le hab
  have hbound : 0 ≤ ‖f b‖ ^ 2 / (2 * b) := by positivity
  linarith

theorem hardy_tail_of_zero {f f' : ℝ → E} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Ici a)) (hf' : ContinuousOn f' (Ici a))
    (hder : ∀ y ∈ Ici a, HasDerivAt f (f' y) y)
    (hmass : IntegrableOn (fun y => ‖f y‖ ^ 2 / y ^ 2) (Ici a))
    (henergy : IntegrableOn (fun y => ‖f' y‖ ^ 2) (Ici a)) (hzero : f a = 0) :
    (1 / 4) * (∫ y in Ici a, ‖f y‖ ^ 2 / y ^ 2) ≤
      ∫ y in Ici a, ‖f' y‖ ^ 2 := by
  simpa only [hzero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, sub_zero] using
    hardy_tail ha hf hf' hder hmass henergy

/-- Averaging the lower endpoint over a compact collar absorbs its trace term without changing
the sharp energy coefficient `4`. This applies to the full cusp profile, including its zero mode. -/
theorem hardy_tail_collar {f f' : ℝ → E} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Ici a)) (hf' : ContinuousOn f' (Ici a))
    (hder : ∀ y ∈ Ici a, HasDerivAt f (f' y) y)
    (hmass : IntegrableOn (fun y => ‖f y‖ ^ 2 / y ^ 2) (Ici a))
    (henergy : IntegrableOn (fun y => ‖f' y‖ ^ 2) (Ici a)) :
    (∫ y in Ici a, ‖f y‖ ^ 2 / y ^ 2) ≤
      4 * (∫ y in Ici a, ‖f' y‖ ^ 2) + 5 * (∫ y in a..2 * a, ‖f y‖ ^ 2 / y ^ 2) := by
  have ha2 : a ≤ 2 * a := by linarith
  have htwo : Ici (2 * a) ⊆ Ici a := Ici_subset_Ici.mpr ha2
  have hlocal : IntervalIntegrable (fun y => ‖f y‖ ^ 2 / y ^ 2) volume a (2 * a) :=
    (((hf.mono (show Icc a (2 * a) ⊆ Ici a from fun _ hy => hy.1)).norm.pow 2).div
      (continuousOn_id.pow 2) (fun y hy => pow_ne_zero _
        (by simpa only [id_eq] using (ha.trans_le hy.1).ne'))).intervalIntegrable_of_Icc ha2
  have hpoint (b : ℝ) (hb : b ∈ Icc a (2 * a)) :
      (1 / 4) * (∫ y in Ici (2 * a), ‖f y‖ ^ 2 / y ^ 2) -
        (∫ y in Ici a, ‖f' y‖ ^ 2) ≤ a * (‖f b‖ ^ 2 / b ^ 2) := by
    have hb0 : 0 < b := ha.trans_le hb.1
    have hsub : Ici b ⊆ Ici a := Ici_subset_Ici.mpr hb.1
    have hm := hmass.mono_set hsub
    have he := henergy.mono_set hsub
    have hh := hardy_tail hb0 (hf.mono hsub) (hf'.mono hsub)
      (fun y hy => hder y (hsub hy)) hm he
    have hM : (∫ y in Ici (2 * a), ‖f y‖ ^ 2 / y ^ 2) ≤
        ∫ y in Ici b, ‖f y‖ ^ 2 / y ^ 2 :=
      setIntegral_mono_set hm
        (Filter.Eventually.of_forall (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)))
        (Filter.Eventually.of_forall (fun _ hy => hb.2.trans hy))
    have hE : (∫ y in Ici b, ‖f' y‖ ^ 2) ≤ ∫ y in Ici a, ‖f' y‖ ^ 2 :=
      setIntegral_mono_set henergy (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hsub)
    have htrace : ‖f b‖ ^ 2 / (2 * b) ≤ a * (‖f b‖ ^ 2 / b ^ 2) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * b) (sq_pos_of_pos hb0)).mpr
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖f b‖) hb0.le) (sub_nonneg.mpr hb.2)]
    linarith
  have hh := intervalIntegral.integral_mono_on ha2
    intervalIntegrable_const (hlocal.const_mul a) hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    smul_eq_mul, show 2 * a - a = a by ring] at hh
  have hh' := (mul_le_mul_iff_right₀ ha).mp hh
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hmass (hmass.mono_set htwo)
  linarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
