import Erdos287.KuznetsovRadial.SameSignAbelRow
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact positive Abel coordinates and the true singular-kernel source identity. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def abelSquareRadius (q r : ℝ) : ℝ := Real.sqrt (r ^ 2 - q ^ 2)

lemma abelSquareRadius_argument_pos {q r : ℝ} (hq : 0 < q) (hr : q < r) : 0 < r ^ 2 - q ^ 2 := by
  nlinarith

lemma abelSquareRadius_pos {q r : ℝ} (hq : 0 < q) (hr : q < r) : 0 < abelSquareRadius q r :=
  Real.sqrt_pos.mpr (abelSquareRadius_argument_pos hq hr)

lemma hasDerivAt_abelSquareRadius {q r : ℝ} (hq : 0 < q) (hr : q < r) :
    HasDerivAt (abelSquareRadius q) (r / abelSquareRadius q r) r := by
  have hh := ((hasDerivAt_id r).pow 2).sub_const (q ^ 2)
  have hd := (Real.hasDerivAt_sqrt (abelSquareRadius_argument_pos hq hr).ne').comp r hh
  convert! hd using 1
  simp only [abelSquareRadius, id_eq, pow_one]
  ring

lemma abelSquareRadius_injOn {q : ℝ} (hq : 0 < q) : InjOn (abelSquareRadius q) (Ioi q) := by
  intro r hr s hs he
  have hh := congrArg (fun t : ℝ => t ^ 2) he
  unfold abelSquareRadius at hh
  rw [Real.sq_sqrt (abelSquareRadius_argument_pos hq hr).le,
    Real.sq_sqrt (abelSquareRadius_argument_pos hq hs).le] at hh
  have hrp : 0 < r := hq.trans hr
  have hsp : 0 < s := hq.trans hs
  nlinarith

lemma abelSquareRadius_image {q : ℝ} (hq : 0 < q) : abelSquareRadius q '' Ioi q = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact abelSquareRadius_pos hq hr
  · intro ht
    have ht' : 0 < t := ht
    let r := Real.sqrt (q ^ 2 + t ^ 2)
    have hr : q < r := by
      have hh := Real.sq_sqrt (show 0 ≤ q ^ 2 + t ^ 2 by positivity)
      have hn := Real.sqrt_nonneg (q ^ 2 + t ^ 2)
      dsimp only [r]
      nlinarith [sq_pos_of_pos ht']
    refine ⟨r, hr, ?_⟩
    unfold abelSquareRadius
    dsimp only [r]
    rw [Real.sq_sqrt (by positivity : 0 ≤ q ^ 2 + t ^ 2), add_sub_cancel_left]
    exact Real.sqrt_sq ht.le

lemma sqrt_add_abelSquareRadius_sq {q r : ℝ} (hq : 0 < q) (hr : q < r) :
    Real.sqrt (q ^ 2 + abelSquareRadius q r ^ 2) = r := by
  rw [abelSquareRadius, Real.sq_sqrt (abelSquareRadius_argument_pos hq hr).le,
    show q ^ 2 + (r ^ 2 - q ^ 2) = r ^ 2 by ring, Real.sqrt_sq (hq.trans hr).le]

theorem integral_abelSquareRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) (f : ℝ → E) :
    (∫ t : ℝ in Ioi 0, f (Real.sqrt (q ^ 2 + t ^ 2))) =
      ∫ r : ℝ in Ioi q, (r / abelSquareRadius q r) • f r := by
  have hh := integral_image_eq_integral_abs_deriv_smul (s := Ioi q) measurableSet_Ioi
    (fun r hr => (hasDerivAt_abelSquareRadius hq hr).hasDerivWithinAt) (abelSquareRadius_injOn hq)
    (fun t : ℝ => f (Real.sqrt (q ^ 2 + t ^ 2)))
  rw [abelSquareRadius_image hq] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [sqrt_add_abelSquareRadius_sq hq hr,
    abs_of_pos (div_pos (hq.trans hr) (abelSquareRadius_pos hq hr))]

theorem integrable_abelSquareRadius_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) (f : ℝ → E) :
    IntegrableOn (fun t : ℝ => f (Real.sqrt (q ^ 2 + t ^ 2))) (Ioi 0) ↔
      IntegrableOn (fun r : ℝ => (r / abelSquareRadius q r) • f r) (Ioi q) := by
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi q) measurableSet_Ioi
    (fun r hr => (hasDerivAt_abelSquareRadius hq hr).hasDerivWithinAt) (abelSquareRadius_injOn hq)
    (fun t : ℝ => f (Real.sqrt (q ^ 2 + t ^ 2)))
  rw [abelSquareRadius_image hq] at hh
  have he : (fun r : ℝ => |r / abelSquareRadius q r| • f (Real.sqrt (q ^ 2 + abelSquareRadius q r ^ 2)))
      =ᵐ[volume.restrict (Ioi q)] (fun r : ℝ => (r / abelSquareRadius q r) • f r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [sqrt_add_abelSquareRadius_sq hq hr,
      abs_of_pos (div_pos (hq.trans hr) (abelSquareRadius_pos hq hr))]
  exact hh.trans (integrable_congr he)

lemma abelSquareRadius_sqrt_add_sq {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    abelSquareRadius q (Real.sqrt (q ^ 2 + t ^ 2)) = t := by
  rw [abelSquareRadius, Real.sq_sqrt (by positivity : 0 ≤ q ^ 2 + t ^ 2), add_sub_cancel_left,
    Real.sqrt_sq ht]

theorem integral_radialSquareShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) (f : ℝ → E) :
    (∫ t : ℝ in Ioi 0, t • f (Real.sqrt (q ^ 2 + t ^ 2))) = ∫ r : ℝ in Ioi q, r • f r := by
  calc
    _ = ∫ t : ℝ in Ioi 0, abelSquareRadius q (Real.sqrt (q ^ 2 + t ^ 2)) •
        f (Real.sqrt (q ^ 2 + t ^ 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [abelSquareRadius_sqrt_add_sq hq (le_of_lt ht)]
    _ = ∫ r : ℝ in Ioi q, (r / abelSquareRadius q r) • (abelSquareRadius q r • f r) :=
      integral_abelSquareRadius hq (fun r => abelSquareRadius q r • f r)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [smul_smul, div_mul_cancel₀ _ (abelSquareRadius_pos hq hr).ne']

/-- The standard genuine Abel integral of the actual Hankel source, with exact normalization. -/
theorem physicalCosineSource_eq_abelIntegral {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 0 < q) :
    physicalCosineSource g q = ∫ r : ℝ in Ioi q,
      (r / Real.sqrt (r ^ 2 - q ^ 2)) • hankelSourceTransform g r := by
  rw [physicalCosineSource_eq_positive_hankelAbelRow g hY]
  exact integral_abelSquareRadius hq (hankelSourceTransform g)

end

end Erdos287.KuznetsovRadial
