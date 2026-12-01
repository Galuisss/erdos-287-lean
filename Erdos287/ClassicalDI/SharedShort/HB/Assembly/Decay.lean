import Erdos287.ClassicalDI.Dispersion.GammaStretchedPayment
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.Start
import Erdos287.RootDistributionReduction.TypeIIDeletionBudget

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem common_scale_small {v : ℝ} (hv : (2 : ℝ) ^ (4096 : ℕ) ≤ v) :
    100 + 100 * v ^ (1 / 1000 : ℝ) ≤ v ^ (1 / 16 : ℝ) / 1000 := by
  have hv1 : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  let w := v ^ (1 / 32 : ℝ)
  have hw : (100000000 : ℝ) ≤ w := by
    have he : ((2 : ℝ) ^ (4096 : ℕ)) ^ (1 / 32 : ℝ) = (2 : ℝ) ^ (128 : ℕ) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (by norm_num : (100000000 : ℝ) ≤ 2 ^ (128 : ℕ)).trans
      (he ▸ Real.rpow_le_rpow (by positivity) hv (by norm_num))
  have ht : v ^ (1 / 1000 : ℝ) ≤ w :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hs : w ^ 2 = v ^ (1 / 16 : ℝ) := by
    dsimp only [w]
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hv1)]
    norm_num
  have hh := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ w by dsimp [w]; positivity)
  nlinarith only [hh, hs, ht, hw]

theorem spectral_power_le_sixteenth_M0 {x : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    x ^ (-(τ / 4)) ≤ Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hv0 : 0 ≤ Real.log x := by have := Threshold.one_le_log_of_quarter_le hx; linarith
  have hp := Dispersion.rpow_le_tiny_linear (Threshold.log_ge_two_pow_thousand hx)
    (a := 1 / 16) (by norm_num)
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  norm_num [τ, typeISmoothingExponent] at hp ⊢
  linarith only [hp, hv0]

/-- Ten original error branches and the retained spectral branch retain the c=18 energy margin. -/
theorem first_cauchy_energy_decay_M0 {N x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) :
    4 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
      (x ^ (-(τ / 4)) + 10 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)) ≤
      Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 18) := by
  have hx := hN.trans hNx
  have hlog := Real.log_le_log (Threshold.pos_of_quarter_le hN) hNx
  have hlogN0 : 0 ≤ Real.log N := by have := Threshold.one_le_log_of_quarter_le hN; linarith
  have ht := Real.rpow_le_rpow hlogN0 hlog (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  have hc := common_scale_small (deletion_log_scale_M26 (Threshold.legacy_quarter_le hx))
  have ht0 : 0 ≤ (Real.log x) ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (hlogN0.trans hlog) _
  have hq0 : 0 ≤ (Real.log x) ^ (1 / 16 : ℝ) := Real.rpow_nonneg (hlogN0.trans hlog) _
  have h44 : (44 : ℝ) ≤ Real.exp 44 := by linarith only [Real.add_one_le_exp (44 : ℝ)]
  calc
    _ ≤ 4 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        (Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) +
          10 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)) := by
      gcongr
      exact spectral_power_le_sixteenth_M0 hx
    _ = 44 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by ring
    _ ≤ Real.exp 44 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by gcongr
    _ = Real.exp (44 + 2 * (Real.log N) ^ (1 / 1000 : ℝ) -
        ((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hc, ht, ht0])

/-- Opening the genuine first Cauchy and adding its complete zero branch gives c=40. -/
theorem first_cauchy_norm_decay_M0 {N x : ℝ} {z : ℂ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hz : ‖z‖ ≤ x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) +
      Real.sqrt (4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        (x ^ (-(τ / 4)) + 10 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)))) :
    ‖z‖ ≤ x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40) := by
  have hx0 := (Threshold.pos_of_quarter_le hN).trans_le hNx
  have hx := hN.trans hNx
  have hc := common_scale_small (deletion_log_scale_M26 (Threshold.legacy_quarter_le hx))
  have hlog0 : 0 ≤ Real.log x := by have := Threshold.one_le_log_of_quarter_le hx; linarith
  have ht0 : 0 ≤ (Real.log x) ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hlog0 _
  have hq0 : 0 ≤ (Real.log x) ^ (1 / 16 : ℝ) := Real.rpow_nonneg hlog0 _
  have hs : Real.sqrt (4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        (x ^ (-(τ / 4)) + 10 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16))) ≤
      x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 36) := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    have hh := mul_le_mul_of_nonneg_left (first_cauchy_energy_decay_M0 hN hNx) (sq_nonneg x)
    convert hh using 1
    · ring
    · rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
  have hzero : Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) ≤
      Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 36) :=
    Real.exp_le_exp.mpr (by linarith only [hq0])
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) +
        x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 36) := hz.trans (add_le_add le_rfl hs)
    _ ≤ 2 * x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 36) := by
      nlinarith only [mul_le_mul_of_nonneg_left hzero hx0.le]
    _ ≤ x * (Real.exp 2 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 36)) := by
      nlinarith only [mul_le_mul_of_nonneg_right htwo
        (mul_nonneg hx0.le (Real.exp_nonneg (-((Real.log x) ^ (1 / 16 : ℝ)) / 36)))]
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hx0.le
      exact Real.exp_le_exp.mpr (by linarith only [hc, ht0])

end
end Erdos287.ClassicalDI.SharedShort.HB
