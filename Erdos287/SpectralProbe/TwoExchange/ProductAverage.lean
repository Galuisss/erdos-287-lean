import Erdos287.SpectralProbe.TwoExchange.AllSigns
import Erdos287.SpectralProbe.TwoExchange.ProductWindows

/-! The actual exceptional-spectrum average over product levels, with divisor multiplicity. -/

namespace Erdos287.SpectralProbe.TwoExchange

noncomputable section

open SingleExchange ExchangeBudget

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem product_exceptional_mass_two_exchange_bound {U V P : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hP : 1 ≤ P)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ))
    (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (S : ℝ), 1 / 4 ≤ S → RadialGap N.pos S I hn0)
    {F : ℝ} (hF : 0 ≤ F)
    (hdiv : ∀ l ∈ positiveSpectralWindow (U * V) ∪ positiveSpectralWindow (2 * (U * V)),
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ p ∈ positiveSpectralWindow U ×ˢ positiveSpectralWindow V,
      exceptionalSurfaceMass (p.1 * p.2).pos T ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0) ≤
      Real.exp 4100000 * F * (1 + Real.log (2 * (U * V))) ^ 2 * (U * V) * coefficientMass I a := by
  let L := U * V
  have hL : 1 ≤ L := by dsimp [L]; nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have htwoL : 1 ≤ 2 * L := by linarith
  have htwoL0 : 0 < 2 * L := by positivity
  have hLe : L ≤ 2 * L := by linarith
  have hPL2 : P ≤ (2 * L) ^ (375 / 512 : ℝ) := hPL.trans
    (Real.rpow_le_rpow hL0.le hLe (by norm_num))
  have h1 := two_exchange_bound hL hP hPL T hT I a hn0 hnPlo hnPhi hgap
  have h2 := two_exchange_bound htwoL hP hPL2 T hT I a hn0 hnPlo hnPhi hgap
  have hY1 : 0 < L ^ (31 / 16 : ℝ) / P := div_pos (Real.rpow_pos_of_pos hL0 _) hP0
  have hY2 : 0 < (2 * L) ^ (31 / 16 : ℝ) / P := div_pos (Real.rpow_pos_of_pos htwoL0 _) hP0
  have hY12 : L ^ (31 / 16 : ℝ) / P ≤ (2 * L) ^ (31 / 16 : ℝ) / P :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow hL0.le hLe (by norm_num)) hP0.le
  have hm := exceptionalRealMean_scale (2 * L) T hY2 hY1 I a hn0
  rw [max_eq_left ((div_le_one hY2).mpr hY12), Real.one_rpow, one_mul] at hm
  have hlog := exchange_dyadic_logarithm hL htwoL0
    (show 2 * L ≤ (2 : ℝ) ^ 17 * L by nlinarith)
  have hlog0 : 0 ≤ 1 + Real.log (2 * L) := by
    have hh := Real.log_nonneg htwoL
    linarith
  have hlog20 : 0 ≤ 1 + Real.log (2 * (2 * L)) := by
    have hh := Real.log_nonneg (show 1 ≤ 2 * (2 * L) by linarith)
    linarith
  have hA := coefficientMass_nonneg I a
  have h2' : exceptionalRealMean (2 * L) T (L ^ (31 / 16 : ℝ) / P) I a hn0 ≤
      648 * Real.exp 4000000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a := by
    apply (hm.trans h2).trans
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ hlog20 (by positivity)).mpr hlog) (Real.exp_pos 4000000).le) htwoL0.le) hA
    convert hh using 1 <;> ring
  have hmain := product_exceptional_mass_le (zero_lt_one.trans_le hU) (zero_lt_one.trans_le hV)
    T hY1.le I a hn0 hdiv
  have hc : (649 : ℝ) ≤ Real.exp 100000 := by linarith [Real.add_one_le_exp 100000]
  calc
    _ ≤ F * (exceptionalRealMean L T (L ^ (31 / 16 : ℝ) / P) I a hn0 +
        exceptionalRealMean (2 * L) T (L ^ (31 / 16 : ℝ) / P) I a hn0) := hmain
    _ ≤ F * (649 * Real.exp 4000000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a) := by
      apply mul_le_mul_of_nonneg_left _ hF
      linarith
    _ ≤ (Real.exp 100000 * Real.exp 4000000) * F *
        (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a := by
      have hh := mul_le_mul_of_nonneg_right hc
        (show 0 ≤ F * Real.exp 4000000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a by positivity)
      convert hh using 1 <;> ring
    _ = _ := by dsimp only [L]; rw [← Real.exp_add]; norm_num

end
end Erdos287.SpectralProbe.TwoExchange
