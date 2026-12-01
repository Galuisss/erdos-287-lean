import Erdos287.DoubleHeight.SameSignWatsonProfile

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false

theorem hasDerivAt_geometricWatsonP (x s : ℝ) :
    HasDerivAt (geometricWatsonP x) (-x * s / (Real.sqrt (1 + s ^ 2)) ^ 3) s := by
  have hroot : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2))
      (2 * s / (2 * Real.sqrt (1 + s ^ 2))) s := by
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (((hasDerivAt_id s).pow 2).const_add 1).sqrt (by positivity : 1 + s ^ 2 ≠ 0)
  have hr : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  convert (hasDerivAt_const s x).div hroot hr using 1
  · funext r
    rfl
  · field_simp
    <;> ring

theorem geometricWatsonP_injOn {x : ℝ} (hx : 0 < x) :
    InjOn (geometricWatsonP x) (Ioi 0) := by
  intro a ha b hb he
  change 0 < a at ha
  change 0 < b at hb
  have hra : Real.sqrt (1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrb : Real.sqrt (1 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have he' := (div_eq_div_iff hra hrb).mp he
  have hroot := mul_left_cancel₀ hx.ne' he'
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hroot
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  exact (sq_eq_sq₀ ha.le hb.le).mp (by linarith only [hsq])

theorem geometricWatsonP_image {x : ℝ} (hx : 0 < x) :
    geometricWatsonP x '' Ioi 0 = Ioo 0 x := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    change 0 < s at hs
    refine ⟨geometricWatsonP_pos hx s, ?_⟩
    have hr : 1 < Real.sqrt (1 + s ^ 2) := by
      apply (Real.lt_sqrt zero_le_one).mpr
      nlinarith only [sq_pos_of_pos hs]
    exact div_lt_self hx hr
  · intro hp
    let s := Real.sqrt ((x / p) ^ 2 - 1)
    have hratio : 1 < x / p := (one_lt_div hp.1).mpr hp.2
    have harg : 0 < (x / p) ^ 2 - 1 := by nlinarith only [hratio]
    have hs : 0 < s := Real.sqrt_pos.mpr harg
    have hs2 : s ^ 2 = (x / p) ^ 2 - 1 := Real.sq_sqrt harg.le
    have hroot : Real.sqrt (1 + s ^ 2) = x / p := by
      rw [show 1 + s ^ 2 = (x / p) ^ 2 by linarith only [hs2]]
      exact Real.sqrt_sq (div_pos hx hp.1).le
    refine ⟨s, hs, ?_⟩
    unfold geometricWatsonP
    rw [hroot]
    field_simp

theorem geometricWatsonP_tail_argument (x s : ℝ) :
    (geometricWatsonP x s) ^ 2 * s ^ 2 = x ^ 2 - (geometricWatsonP x s) ^ 2 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  unfold geometricWatsonP
  field_simp
  nlinarith only [hsq]

theorem integral_geometricWatsonP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {x : ℝ} (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), ((geometricWatsonP x s) ^ 2 * s / Real.sqrt (1 + s ^ 2)) •
      f (geometricWatsonP x s)) = x • ∫ p in Ioo (0 : ℝ) x, f p := by
  have hchange : (∫ s in Ioi (0 : ℝ), (x * s / (Real.sqrt (1 + s ^ 2)) ^ 3) •
      f (geometricWatsonP x s)) = ∫ p in Ioo (0 : ℝ) x, f p := by
    have hi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ (hasDerivAt_geometricWatsonP x s).hasDerivWithinAt)
      (geometricWatsonP_injOn hx) f
    rw [geometricWatsonP_image hx] at hi
    symm
    convert hi using 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    dsimp only
    congr 1
    have hp : 0 < x * s / (Real.sqrt (1 + s ^ 2)) ^ 3 := by positivity
    have hneg : -x * s / (Real.sqrt (1 + s ^ 2)) ^ 3 < 0 := by
      calc
        _ = -(x * s / (Real.sqrt (1 + s ^ 2)) ^ 3) := by ring
        _ < 0 := neg_lt_zero.mpr hp
    rw [abs_of_neg hneg]
    ring
  rw [← hchange, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [smul_smul]
  congr 1
  unfold geometricWatsonP
  field_simp
  <;> ring

end
end Erdos287.DoubleHeight
