import Erdos287.KuznetsovRadial.SameSignNeumannArithmetic
import Erdos287.KuznetsovRadial.OrdinaryCutoffTrace

/-! Actual Weil summability for every linearly vanishing ordinary-cusp physical profile. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare BesselTransform
open scoped Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def ordinaryLinearGeometricTerm {N : ℕ} (n m : ℕ) (φ : ℝ → ℂ) (q : Modulus N) : ℂ :=
  star (kloostermanSum q.val n m) * ((1 / (q.val : ℝ) : ℝ) •
    φ (ordinaryPhysicalArgument n m q))

def ordinaryLinearGeometricMajorant {N : ℕ} (n m : ℕ) (C : ℝ) (q : Modulus N) : ℝ :=
  (C * (4 * Real.pi * Real.sqrt ((n : ℝ) * m))) *
    ((Real.sqrt m) * (q.val.divisors.card : ℝ) *
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)))

theorem summable_ordinaryLinearGeometricMajorant {N : ℕ} (n m : ℕ) (C : ℝ) :
    Summable (ordinaryLinearGeometricMajorant (N := N) n m C) := by
  have hinj : Function.Injective (fun q : Modulus N => q.val) := Subtype.val_injective
  have hs := ((SinglePrimeMoment.divisor_rpow_summable (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective hinj).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : Modulus N => (Real.sqrt m) * (q.val.divisors.card : ℝ) *
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    dsimp only [Function.comp_apply]
    ring
  exact hs'.mul_left _

theorem norm_ordinaryLinearGeometricTerm_le {N : ℕ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x, 0 < x → x ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) → ‖φ x‖ ≤ C * x)
    (q : Modulus N) :
    ‖ordinaryLinearGeometricTerm n m φ q‖ ≤ ordinaryLinearGeometricMajorant n m C q := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  have hX : 0 < X := by dsimp only [X]; positivity
  have hR : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.1
  have hR0 : 0 < (q.val : ℝ) := zero_lt_one.trans_le hR
  have hc : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
  have hcR : (q.val : ℝ) ≤ q.val := le_rfl
  have hx : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q = X / (q.val : ℝ) := by
    simp only [ordinaryPhysicalArgument, Int.natAbs_natCast, X]
  have harg : 0 < ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q :=
    ordinaryPhysicalArgument_pos (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q
  have hargX : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q ≤ X := by
    rw [hx]
    exact div_le_self hX.le hR
  have hφb := hφ _ harg hargX
  have hK := norm_kloostermanSum_le_seed q.val n m hm
  rw [ordinaryLinearGeometricTerm, norm_mul, norm_star, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hR0)]
  calc
    _ ≤ ((q.val.divisors.card : ℝ) * Real.sqrt m * Real.sqrt q.val) *
        ((1 / (q.val : ℝ)) * (C * (X / (q.val : ℝ)))) := by
      rw [← hx]
      exact mul_le_mul hK (mul_le_mul_of_nonneg_left hφb (by positivity)) (by positivity) (by positivity)
    _ = (C * X) * ((q.val.divisors.card : ℝ) * Real.sqrt m *
        Real.sqrt q.val / (q.val : ℝ) ^ 2) := by ring
    _ ≤ (C * X) * ((q.val.divisors.card : ℝ) * Real.sqrt m *
        Real.sqrt q.val / (q.val : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hc.le hcR 2)
    _ = _ := by
      have he : Real.sqrt q.val / (q.val : ℝ) ^ 2 =
          (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hc]
        norm_num
      unfold ordinaryLinearGeometricMajorant
      dsimp only [X]
      rw [show ((q.val.divisors.card : ℝ) * Real.sqrt m * Real.sqrt q.val /
          (q.val : ℝ) ^ 2) =
          (Real.sqrt m * (q.val.divisors.card : ℝ)) *
            (Real.sqrt q.val / (q.val : ℝ) ^ 2) by ring, he]

theorem summable_norm_ordinaryLinearGeometricTerm {N : ℕ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x, 0 < x → x ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) → ‖φ x‖ ≤ C * x) :
    Summable (fun q : Modulus N => ‖ordinaryLinearGeometricTerm n m φ q‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_ordinaryLinearGeometricTerm_le hn hm hC hφ)
    (summable_ordinaryLinearGeometricMajorant n m C)

end

end Erdos287.KuznetsovRadial
