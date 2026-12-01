module

public import Erdos287.MaassPoincare.ZeroMode.Tail
public import Erdos287.MaassPoincare.LiftFourierTail

@[expose] public section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set Filter
open scoped Topology

/-- Exact weighted cusp mass of a genuine complex Euler power above every positive height. -/
lemma power_tail_mass {a : ℝ} (ha : a < 1 / 2) (ρ : ℂ) {b : ℝ} (hb : 0 < b) :
    (∫ y in Ici b, ‖ρ * power a y / (y : ℂ)‖ ^ 2) =
      ‖ρ‖ ^ 2 * (b ^ (2 * a - 1) / (1 - 2 * a)) := by
  have heq : (fun y : ℝ => ‖ρ * power a y / (y : ℂ)‖ ^ 2) =ᵐ[volume.restrict (Ici b)]
      (fun y : ℝ => ‖ρ‖ ^ 2 * y ^ (2 * a - 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [mul_div_assoc, norm_mul, mul_pow, norm_power_div_sq a (hb.trans_le hy)]
  rw [integral_congr_ae heq, integral_const_mul, ← restrict_Ioi_eq_restrict_Ici,
    integral_Ioi_rpow_of_lt (by linarith : 2 * a - 2 < -1) hb]
  congr 1
  rw [show 2 * a - 2 + 1 = 2 * a - 1 by ring]
  rw [show 2 * a - 1 = -(1 - 2 * a) by ring, div_neg, neg_div, neg_neg]

/-- A negative Euler branch violates the actual `O(1/b)` strip packing estimate at small height,
unless its coefficient is zero. -/
lemma coefficient_eq_zero_of_small_height_mass_bound {a : ℝ} (ha : a < 0) (ρ : ℂ)
    (C M : ℝ)
    (hbound : ∀ b, 0 < b → (∫ y in Ici b, ‖ρ * power a y / (y : ℂ)‖ ^ 2) ≤ (1 + C / b) * M) :
    ρ = 0 := by
  have hpositive : 0 < 1 - 2 * a := by linarith
  have hmul (b : ℝ) (hb : 0 < b) : ‖ρ‖ ^ 2 / (1 - 2 * a) ≤
      (b ^ (1 - 2 * a) + C * b ^ (-2 * a)) * M := by
    have hh := mul_le_mul_of_nonneg_left (hbound b hb)
      (le_of_lt (Real.rpow_pos_of_pos hb (1 - 2 * a)))
    rw [power_tail_mass (by linarith : a < 1 / 2) ρ hb] at hh
    have hleft : b ^ (1 - 2 * a) * (‖ρ‖ ^ 2 * (b ^ (2 * a - 1) / (1 - 2 * a))) =
        ‖ρ‖ ^ 2 / (1 - 2 * a) := by
      have hp : b ^ (1 - 2 * a) * b ^ (2 * a - 1) = 1 := by
        rw [← Real.rpow_add hb, show (1 - 2 * a) + (2 * a - 1) = 0 by ring, Real.rpow_zero]
      calc
        _ = ‖ρ‖ ^ 2 / (1 - 2 * a) * (b ^ (1 - 2 * a) * b ^ (2 * a - 1)) := by ring
        _ = _ := by rw [hp, mul_one]
    have hright : b ^ (1 - 2 * a) * ((1 + C / b) * M) =
        (b ^ (1 - 2 * a) + C * b ^ (-2 * a)) * M := by
      have hp : b ^ (1 - 2 * a) / b = b ^ (-2 * a) := by
        calc
          _ = b ^ (1 - 2 * a) / b ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = b ^ ((1 - 2 * a) - 1) := (Real.rpow_sub hb _ _).symm
          _ = _ := by congr 1; ring
      calc
        _ = (b ^ (1 - 2 * a) + C * (b ^ (1 - 2 * a) / b)) * M := by ring
        _ = _ := by rw [hp]
    rwa [hleft, hright] at hh
  have hp : Tendsto (fun b : ℝ => b ^ (1 - 2 * a)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero hpositive)
  have hq : Tendsto (fun b : ℝ => b ^ (-2 * a)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero (by linarith))
  have hlim : Tendsto (fun b : ℝ => (b ^ (1 - 2 * a) + C * b ^ (-2 * a)) * M)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_add, zero_mul] using (hp.add (hq.const_mul C)).mul_const M
  have hz : ‖ρ‖ ^ 2 / (1 - 2 * a) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (eventually_mem_nhdsWithin.mono (fun b hb => hmul b hb))
  have hn : ‖ρ‖ ^ 2 ≤ 0 := (div_le_iff₀ hpositive).mp hz |>.trans_eq (zero_mul _)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg ρ])

/-- Every genuine quotient vector whose constant term is a negative Euler power has zero constant
term. Both ends of the cusp coordinate are controlled by the actual surface mass. -/
lemma surface_zeroMode_coefficient_eq_zero_of_negative_power {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {a : ℝ} (ha : a < 0) (ρ : ℂ)
    (hρ : ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u) 0 y = ρ * power a y) :
    ρ = 0 := by
  apply coefficient_eq_zero_of_small_height_mass_bound ha ρ (Real.pi / N) (‖u‖ ^ 2)
  intro b hb
  have heq : (fun y : ℝ => ‖heightFourierCoefficient (surfaceL2Lift u) 0 y / (y : ℂ)‖ ^ 2)
      =ᵐ[volume.restrict (Ici b)] (fun y => ‖ρ * power a y / (y : ℂ)‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae hρ, ae_restrict_mem measurableSet_Ici] with y hy hyb
    rw [hy (hb.trans_le hyb)]
  rw [← integral_congr_ae heq]
  convert surfaceL2Lift_fourier_quotient_square_mass_le hN u 0 hb using 1
  congr 2
  ring

end Erdos287.MaassPoincare.ZeroMode
