import Erdos287.DoubleHeight.MixedNeumannArithmetic
import Erdos287.KuznetsovRadial.SameSignMixedCutoffTrace

/-! Actual Weil summability for every linearly vanishing mixed-cusp physical profile. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare BesselTransform
open scoped Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def mixedLinearGeometricTerm {u v : ℕ} (n m : ℕ) (φ : ℝ → ℂ) (q : MixedModulus u v) : ℂ :=
  star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
    φ (mixedPhysicalArgument n m q))

def mixedLinearGeometricMajorant {u v : ℕ} (n m : ℕ) (C : ℝ) (q : MixedModulus u v) : ℝ :=
  (C * (4 * Real.pi * Real.sqrt ((n : ℝ) * m))) *
    ((Real.sqrt m) * ((v * q.val).divisors.card : ℝ) *
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)))

theorem summable_mixedLinearGeometricMajorant {u v : ℕ} (hv : 0 < v) (n m : ℕ) (C : ℝ) :
    Summable (mixedLinearGeometricMajorant (u := u) (v := v) n m C) := by
  have hinj : Function.Injective (fun q : MixedModulus u v => v * q.val) := by
    intro q r h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hv h)
  have hs := ((SinglePrimeMoment.divisor_rpow_summable (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective hinj).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : MixedModulus u v => (Real.sqrt m) * ((v * q.val).divisors.card : ℝ) *
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    dsimp only [Function.comp_apply]
    ring
  exact hs'.mul_left _

theorem norm_mixedLinearGeometricTerm_le {u v : ℕ} (hu : 0 < u)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x, 0 < x → x ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) → ‖φ x‖ ≤ C * x)
    (q : MixedModulus u v) :
    ‖mixedLinearGeometricTerm n m φ q‖ ≤ mixedLinearGeometricMajorant n m C q := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  have hX : 0 < X := by dsimp only [X]; positivity
  have hR := mixedRealModulus_one_le hu q
  have hR0 : 0 < mixedRealModulus q := zero_lt_one.trans_le hR
  have hc : (0 : ℝ) < (v * q.val : ℕ) := by exact_mod_cast q.property.1
  have hcR := mixedRealModulus_ge_arithmetic hu q
  have hx : mixedPhysicalArgument (n : ℤ) (m : ℤ) q = X / mixedRealModulus q := by
    simp only [mixedPhysicalArgument, Int.natAbs_natCast, X]
  have harg : 0 < mixedPhysicalArgument (n : ℤ) (m : ℤ) q :=
    mixedPhysicalArgument_pos hu (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q
  have hargX : mixedPhysicalArgument (n : ℤ) (m : ℤ) q ≤ X := by
    rw [hx]
    exact div_le_self hX.le hR
  have hφb := hφ _ harg hargX
  have hK := norm_mixedKloostermanSum_le_seed q n m hm
  rw [mixedLinearGeometricTerm, norm_mul, norm_star, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hR0)]
  calc
    _ ≤ (((v * q.val).divisors.card : ℝ) * Real.sqrt m * Real.sqrt (v * q.val : ℕ)) *
        ((1 / mixedRealModulus q) * (C * (X / mixedRealModulus q))) := by
      rw [← hx]
      exact mul_le_mul hK (mul_le_mul_of_nonneg_left hφb (by positivity)) (by positivity) (by positivity)
    _ = (C * X) * (((v * q.val).divisors.card : ℝ) * Real.sqrt m *
        Real.sqrt (v * q.val : ℕ) / mixedRealModulus q ^ 2) := by ring
    _ ≤ (C * X) * (((v * q.val).divisors.card : ℝ) * Real.sqrt m *
        Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hc.le hcR 2)
    _ = _ := by
      have he : Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2 =
          ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hc]
        norm_num
      unfold mixedLinearGeometricMajorant
      dsimp only [X]
      rw [show (((v * q.val).divisors.card : ℝ) * Real.sqrt m * Real.sqrt (v * q.val : ℕ) /
          ((v * q.val : ℕ) : ℝ) ^ 2) =
          (Real.sqrt m * ((v * q.val).divisors.card : ℝ)) *
            (Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2) by ring, he]

theorem summable_norm_mixedLinearGeometricTerm {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x, 0 < x → x ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) → ‖φ x‖ ≤ C * x) :
    Summable (fun q : MixedModulus u v => ‖mixedLinearGeometricTerm n m φ q‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_mixedLinearGeometricTerm_le hu hn hm hC hφ)
    (summable_mixedLinearGeometricMajorant hv n m C)

end

end Erdos287.KuznetsovRadial
