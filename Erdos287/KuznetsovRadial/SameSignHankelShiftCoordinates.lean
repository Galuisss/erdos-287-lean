module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-! The exact positive radial frequency change q ↦ sqrt(1+q²), including its Jacobian. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

def hankelShiftRadius (q : ℝ) : ℝ := Real.sqrt (1 + q ^ 2)

lemma hasDerivAt_hankelShiftRadius (q : ℝ) :
    HasDerivAt hankelShiftRadius (q / Real.sqrt (1 + q ^ 2)) q := by
  have hh := ((hasDerivAt_pow 2 q).const_add 1).sqrt (by positivity : 1 + q ^ 2 ≠ 0)
  convert hh using 1
  · funext r
    rfl
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

lemma hankelShiftRadius_injOn : InjOn hankelShiftRadius (Ioi 0) := by
  intro q hq r hr he
  have hs := congrArg (fun t : ℝ => t ^ 2) he
  simp only [hankelShiftRadius, Real.sq_sqrt (by positivity : 0 ≤ 1 + q ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + r ^ 2)] at hs
  exact (sq_eq_sq₀ hq.le hr.le).mp (by linarith only [hs])

lemma hankelShiftRadius_image : hankelShiftRadius '' Ioi 0 = Ioi 1 := by
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    apply (Real.lt_sqrt zero_le_one).mpr
    nlinarith only [sq_pos_of_pos hq]
  · intro ht
    change 1 < t at ht
    have hp : 0 < t ^ 2 - 1 := by nlinarith only [ht]
    refine ⟨Real.sqrt (t ^ 2 - 1), Real.sqrt_pos.mpr hp, ?_⟩
    rw [hankelShiftRadius, Real.sq_sqrt hp.le,
      show 1 + (t ^ 2 - 1) = t ^ 2 by ring,
      Real.sqrt_sq (by linarith only [ht] : 0 ≤ t)]

theorem integral_hankelShiftRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ q in Ioi (0 : ℝ), q • f (hankelShiftRadius q)) =
      ∫ t in Ioi (1 : ℝ), t • f t := by
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun q _ => (hasDerivAt_hankelShiftRadius q).hasDerivWithinAt)
    hankelShiftRadius_injOn (fun t => t • f t)
  rw [hankelShiftRadius_image] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  dsimp only
  rw [abs_of_pos (div_pos hq (Real.sqrt_pos.mpr (by positivity))), smul_smul]
  congr 1
  exact (div_mul_cancel₀ q (Real.sqrt_pos.mpr (by positivity : 0 < 1 + q ^ 2)).ne').symm

end

end Erdos287.KuznetsovRadial
