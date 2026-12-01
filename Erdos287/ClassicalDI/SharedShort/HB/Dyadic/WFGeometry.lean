import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Exponent

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The new WF split keeps the short factor separated from the original HB short dyad. -/
theorem short_dyad_separation_M0 {N x nu V S : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (hV : 0 ≤ V)
    (hscale : x ^ nu ≤ 2 * V) (hshort : S ≤ x ^ (nu - τ)) :
    S ≤ V * N ^ (-(1 / 20000000000 : ℝ)) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have h2 : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (by norm_num : (2 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power hN)
  have hdec : x ^ (-τ) ≤ N ^ (-τ) :=
    Real.rpow_le_rpow_of_nonpos hN0 hNx (by norm_num [τ])
  have hsmall : 2 * N ^ (-τ) ≤ N ^ (-(1 / 20000000000 : ℝ)) := by
    calc
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (-τ) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN0.le _)
      _ = N ^ (1 / (10 : ℝ) ^ 18 - τ) := by rw [← Real.rpow_add hN0]; congr 1
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [τ])
  calc
    _ ≤ x ^ (nu - τ) := hshort
    _ = x ^ nu * x ^ (-τ) := by rw [← Real.rpow_add hx0]; congr 1
    _ ≤ (2 * V) * N ^ (-τ) := mul_le_mul hscale hdec (Real.rpow_nonneg hx0.le _) (by positivity)
    _ = V * (2 * N ^ (-τ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hV

theorem wf_long_coarse_bound_M0 {N x theta xi nu r : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v)) (hregion : Block theta xi)
    (hnu : 1 - 3 * σ theta xi - Payment.dyadicSlack ≤ nu)
    (hnu' : nu ≤ 1 / 4 + Payment.dyadicSlack) (hr : r ≤ x ^ (b - nu + τ)) :
    r ≤ N ^ (47 / 100 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hE0 : 0 ≤ b - nu + τ := by norm_num [b, τ, Payment.dyadicSlack] at hnu' ⊢; linarith only [hnu']
  have hE : (1 + 2 * IntervalMean.v) * (b - nu + τ) ≤ 47 / 100 := by
    rcases hregion with ⟨htheta0, htheta1, hxi0, hxi1⟩
    dsimp [σ, δ, τ, b, Payment.dyadicSlack, IntervalMean.v] at *
    linarith
  calc
    _ ≤ x ^ (b - nu + τ) := hr
    _ ≤ (N ^ (1 + 2 * IntervalMean.v)) ^ (b - nu + τ) := Real.rpow_le_rpow hx0.le hxN hE0
    _ = N ^ ((1 + 2 * IntervalMean.v) * (b - nu + τ)) := (Real.rpow_mul hN0.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 hE

end
end Erdos287.ClassicalDI.SharedShort.HB
