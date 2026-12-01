import Erdos287.DIAverage.ClosedProductEnergy.Windows
import Erdos287.DIAverage.Endpoint
import Erdos287.SpectralProbe.TwoExchange.AllSigns

/-! The original exceptional PVM energy on both level windows and their closed-left endpoint. -/

namespace Erdos287.DIAverage

noncomputable section

open DIBilinear SpectralProbe SpectralProbe.TwoExchange SpectralProbe.ExchangeBudget

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem two_level_exceptional_means_bound {L P : ℝ}
    (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L ^ (375 / 512 : ℝ))
    (T : ℝ) (hT : 1 / 4 ≤ T) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ))
    (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (S : ℝ), 1 / 4 ≤ S → SingleExchange.RadialGap N.pos S I hn0) :
    exceptionalRealMean L T (L ^ (31 / 16 : ℝ) / P) I a hn0 +
      exceptionalRealMean (2 * L) T (L ^ (31 / 16 : ℝ) / P) I a hn0 ≤
      Real.exp 4100000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have htwoL : 1 ≤ 2 * L := by linarith
  have htwoL0 : 0 < 2 * L := by positivity
  have hLe : L ≤ 2 * L := by linarith
  have hPL2 : P ≤ (2 * L) ^ (375 / 512 : ℝ) := hPL.trans (Real.rpow_le_rpow hL0.le hLe (by norm_num))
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
  have hc : (649 : ℝ) ≤ Real.exp 100000 := by linarith [Real.add_one_le_exp 100000]
  have hh := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ Real.exp 4000000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a by positivity)
  rw [show Real.exp 4100000 = Real.exp 100000 * Real.exp 4000000 by rw [← Real.exp_add]; norm_num]
  nlinarith

theorem closed_endpoint_exceptional_sum_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 0 < P) (hPL : P ≤ L)
    (T : ℝ) (hT : 1 / 4 ≤ T) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∑ l ∈ closedLevelEndpoint L, exceptionalSurfaceMass l.pos T (L ^ (31 / 16 : ℝ) / P) I a hn0) ≤
      200000000 * L * coefficientMass I a := by
  have hpoint (l : ℕ+) (hl : l ∈ closedLevelEndpoint L) :
      exceptionalSurfaceMass l.pos T (L ^ (31 / 16 : ℝ) / P) I a hn0 ≤
        200000000 * L * coefficientMass I a := by
    have he := (mem_closedLevelEndpoint L l).mp hl
    have hh := exceptional_left_endpoint_bound l.pos T hT hP (hPL.trans_eq he.symm) I a hn0 hnPhi
    simpa only [he, coefficientMass] using hh
  calc
    _ ≤ ∑ _l ∈ closedLevelEndpoint L, 200000000 * L * coefficientMass I a := Finset.sum_le_sum hpoint
    _ = ((closedLevelEndpoint L).card : ℝ) * (200000000 * L * coefficientMass I a) := by simp
    _ ≤ 1 * (200000000 * L * coefficientMass I a) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast closedLevelEndpoint_card L) (by positivity [coefficientMass_nonneg I a])
    _ = _ := one_mul _

theorem closed_product_exceptional_bound {U V P : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hP : 1 ≤ P)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ)) (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (S : ℝ), 1 / 4 ≤ S → SingleExchange.RadialGap N.pos S I hn0)
    {F : ℝ} (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : dyadicPairWindow U V, exceptionalSurfaceMass (closedPairLevel q).pos T
      ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0) ≤
      Real.exp 4200000 * F * (1 + Real.log (2 * (U * V))) ^ 2 * (U * V) * coefficientMass I a := by
  let L := U * V
  have hL : 1 ≤ L := by dsimp [L]; nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hPL' : P ≤ L := hPL.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (375 / 512 : ℝ) ≤ 1))
  let Z := L ^ (31 / 16 : ℝ) / P
  have hZ : 0 < Z := div_pos (Real.rpow_pos_of_pos hL0 _) hP0
  let f : ℕ+ → ℝ := fun l => exceptionalSurfaceMass l.pos T Z I a hn0
  have hs := closedPair_sum_windows_le (zero_le_one.trans hU) (zero_le_one.trans hV) f
    (fun l => exceptionalSurfaceMass_nonneg l.pos T hZ.le I a hn0) hdiv
  have hmean (C : ℝ) : (∑ l ∈ positiveSpectralWindow C, f l) = exceptionalRealMean C T Z I a hn0 := by
    rw [sum_positiveSpectralWindow]
    rfl
  rw [hmean, hmean] at hs
  have htwo := two_level_exceptional_means_bound hL hP hPL T hT I a hn0 hnPlo hnPhi hgap
  have hend := closed_endpoint_exceptional_sum_bound hL hP0 hPL' T hT I a hn0 hnPhi
  have hK : 1 ≤ (1 + Real.log (2 * L)) ^ 2 := one_le_pow₀ (by
    have hh := Real.log_nonneg (show 1 ≤ 2 * L by linarith)
    linarith)
  have hA := coefficientMass_nonneg I a
  have hc : (200000000 : ℝ) ≤ Real.exp 4100000 := by
    have he : (2050001 : ℝ) ≤ Real.exp 2050000 := by linarith [Real.add_one_le_exp 2050000]
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2050001) he 2
    have heq : Real.exp (2050000 : ℝ) ^ 2 = Real.exp 4100000 := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [heq] at hh
    norm_num at hh
    linarith
  have hend' : (∑ l ∈ closedLevelEndpoint L, f l) ≤
      Real.exp 4100000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a := by
    apply hend.trans
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hc.trans (le_mul_of_one_le_right (Real.exp_pos _).le hK)) hL0.le) hA
    exact hh
  have hc2 : (2 : ℝ) * Real.exp 4100000 ≤ Real.exp 4200000 := by
    have hh : (2 : ℝ) ≤ Real.exp 100000 := by linarith [Real.add_one_le_exp 100000]
    calc
      _ ≤ Real.exp 100000 * Real.exp 4100000 := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  apply hs.trans
  calc
    _ ≤ F * (2 * Real.exp 4100000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a) := by
      apply mul_le_mul_of_nonneg_left _ hF
      linarith
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hF)
          (sq_nonneg (1 + Real.log (2 * L)))) hL0.le) hA
      convert hh using 1 <;> ring

end
end Erdos287.DIAverage
