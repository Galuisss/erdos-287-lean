import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.LargeBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem typeIIShared_zero_energy_log_margin {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    8 + 2 * v ^ (1 / 1000 : ℝ) ≤ Real.sqrt v / 16 := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have ha : (64 : ℝ) ≤ v ^ (1 / 4 : ℝ) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64 ^ 4)
      (show (64 : ℝ) ^ 4 ≤ v by linarith only [hv]) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have he : ((64 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 64 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
    simpa only [he] using hh
  have hs : (v ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt v := by
    rw [← Real.rpow_mul_natCast hv0, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hm := mul_nonneg (sub_nonneg.mpr ha) (Real.rpow_nonneg hv0 (1 / 4 : ℝ))
  rw [sub_mul, ← pow_two, hs] at hm
  have hp : v ^ (1 / 1000 : ℝ) ≤ v ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hslarge : 4096 ≤ Real.sqrt v := by nlinarith only [ha, hs]
  linarith only [hm, hp, hslarge]

theorem typeIIShared_zero_energy_power_margin {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    -(1 / 40000000000 : ℝ) * v ≤ -Real.sqrt v / 8 := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hs0 := Real.sqrt_nonneg v
  have hs := Real.sq_sqrt hv0
  have hslarge : (10 : ℝ) ^ 12 ≤ Real.sqrt v := by
    have hh := Real.sqrt_le_sqrt
      (show ((10 : ℝ) ^ 12) ^ (2 : ℕ) ≤ v by nlinarith only [hv])
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 12)] using hh
  have hlinear : (10 : ℝ) ^ 12 * Real.sqrt v ≤ v := by
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hslarge) hs0]
  nlinarith only [hlinear, hs0]

theorem typeIIShared_zero_energy_decay {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    4 * Real.exp (2 * v ^ (1 / 1000 : ℝ)) *
      (Real.exp (-Real.sqrt v / 8) + Real.exp (-(1 / 40000000000 : ℝ) * v)) ≤
      Real.exp (-Real.sqrt v / 16) := by
  have hlarge := Real.exp_le_exp.mpr (typeIIShared_zero_energy_power_margin hv)
  have he : Real.exp (2 * v ^ (1 / 1000 : ℝ) - Real.sqrt v / 8) =
      Real.exp (2 * v ^ (1 / 1000 : ℝ)) * Real.exp (-Real.sqrt v / 8) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ 4 * Real.exp (2 * v ^ (1 / 1000 : ℝ)) *
        (Real.exp (-Real.sqrt v / 8) + Real.exp (-Real.sqrt v / 8)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hlarge) (by positivity)
    _ = 8 * Real.exp (2 * v ^ (1 / 1000 : ℝ) - Real.sqrt v / 8) := by rw [he]; ring
    _ ≤ Real.exp 8 * Real.exp (2 * v ^ (1 / 1000 : ℝ) - Real.sqrt v / 8) :=
      mul_le_mul_of_nonneg_right
        (show (8 : ℝ) ≤ Real.exp 8 by linarith only [Real.add_one_le_exp (8 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (8 + 2 * v ^ (1 / 1000 : ℝ) - Real.sqrt v / 8) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [typeIIShared_zero_energy_log_margin hv])

theorem typeIIShared_zero_cauchy_budget {v M V S F G A Z : ℝ}
    (hv : (10 : ℝ) ^ 24 ≤ v) (hM : 0 ≤ M) (hS : 0 < S) (hF : 0 < F)
    (hA0 : 0 ≤ A) (hZ0 : 0 ≤ Z)
    (hG : G ≤ 2 * S * Real.exp (v ^ (1 / 1000 : ℝ)))
    (hA : A ≤ 2 * M * Real.exp (v ^ (1 / 1000 : ℝ)))
    (hZ : Z ≤ M * V ^ 2 / (F * S) *
      (Real.exp (-Real.sqrt v / 8) + Real.exp (-(1 / 40000000000 : ℝ) * v))) :
    G * A * Z ≤ (M * V) ^ 2 / F * Real.exp (-Real.sqrt v / 16) := by
  have hGA := mul_le_mul hG hA hA0 (by positivity)
  calc
    _ ≤ (2 * S * Real.exp (v ^ (1 / 1000 : ℝ))) *
        (2 * M * Real.exp (v ^ (1 / 1000 : ℝ))) *
        (M * V ^ 2 / (F * S) *
          (Real.exp (-Real.sqrt v / 8) + Real.exp (-(1 / 40000000000 : ℝ) * v))) :=
      mul_le_mul hGA hZ hZ0 (by positivity)
    _ = (M * V) ^ 2 / F * (4 * Real.exp (2 * v ^ (1 / 1000 : ℝ)) *
        (Real.exp (-Real.sqrt v / 8) + Real.exp (-(1 / 40000000000 : ℝ) * v))) := by
      have he : Real.exp (2 * v ^ (1 / 1000 : ℝ)) =
          Real.exp (v ^ (1 / 1000 : ℝ)) * Real.exp (v ^ (1 / 1000 : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      field_simp [hS.ne', hF.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (typeIIShared_zero_energy_decay hv) (by positivity)

end
end Erdos287.PairPrimeMoment
