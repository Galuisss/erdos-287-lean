import Erdos287.DIAverage.ClosedProductEnergy.Exceptional
import Erdos287.DIAverage.ProductColumnMass

/-! The averaged first-column energy on the actual closed dyadic modulus carrier. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set DIBilinear MaassPoincare KuznetsovRadial SpectralProbe SpectralResolution
  SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem closed_product_regular_bound {U V P : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hP : 0 < P) (hPL : P ≤ U * V) (I : Finset ℤ) (a : ℤ → ℂ) :
    (∑ q : dyadicPairWindow U V, Real.exp 301000 * (1 + P / (closedPairLevel q : ℝ)) * coefficientMass I a) ≤
      8 * Real.exp 301000 * (U * V) * coefficientMass I a := by
  have hU0 := zero_lt_one.trans_le hU
  have hV0 := zero_lt_one.trans_le hV
  have hA := coefficientMass_nonneg I a
  have hp (q : dyadicPairWindow U V) :
      Real.exp 301000 * (1 + P / (closedPairLevel q : ℝ)) * coefficientMass I a ≤
        2 * Real.exp 301000 * coefficientMass I a := by
    have hlevel := (closedPairLevel_bounds hU0.le hV0.le q).1
    have hN0 : (0 : ℝ) < (closedPairLevel q : ℝ) := by exact_mod_cast (closedPairLevel q).pos
    have hratio : 1 + P / (closedPairLevel q : ℝ) ≤ 2 := by
      linarith [(div_le_one hN0).mpr (hPL.trans hlevel)]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (Real.exp_pos 301000).le) hA
    convert hh using 1 <;> ring
  calc
    _ ≤ ∑ _q : dyadicPairWindow U V, 2 * Real.exp 301000 * coefficientMass I a :=
      Finset.sum_le_sum (fun q _ => hp q)
    _ = ((dyadicPairWindow U V).card : ℝ) * (2 * Real.exp 301000 * coefficientMass I a) := by simp
    _ ≤ (4 * U * V) * (2 * Real.exp 301000 * coefficientMass I a) :=
      mul_le_mul_of_nonneg_right (dyadicPairWindow_card hU0.le hV0.le) (by positivity)
    _ = _ := by ring

/-- Full regular budget plus the original exceptional mass, including the left endpoint. -/
theorem closed_product_first_energy_bound {U V P : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hP : 1 ≤ P)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ)) (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (S : ℝ), 1 / 4 ≤ S → SingleExchange.RadialGap N.pos S I hn0)
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : dyadicPairWindow U V,
      (Real.exp 301000 * (1 + P / (closedPairLevel q : ℝ)) * coefficientMass I a +
        exceptionalSurfaceMass (closedPairLevel q).pos T ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0)) ≤
      Real.exp 4300000 * F * (1 + Real.log (2 * (U * V))) ^ 2 * (U * V) * coefficientMass I a := by
  let L := U * V
  have hL : 1 ≤ L := by dsimp [L]; nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hPL' : P ≤ L := hPL.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (375 / 512 : ℝ) ≤ 1))
  have hreg := closed_product_regular_bound hU hV hP0 hPL' I a
  have hexc := closed_product_exceptional_bound hU hV hP hPL T hT I a hn0 hnPlo hnPhi hgap
    (zero_le_one.trans hF) hdiv
  have hA := coefficientMass_nonneg I a
  have hK : 1 ≤ 1 + Real.log (2 * L) := by linarith [Real.log_nonneg (show 1 ≤ 2 * L by linarith)]
  have hFK : 1 ≤ F * (1 + Real.log (2 * L)) ^ 2 := by
    have hs : 1 ≤ (1 + Real.log (2 * L)) ^ 2 := one_le_pow₀ hK
    exact hF.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (zero_le_one.trans hF))
  have hc8 : (8 : ℝ) * Real.exp 301000 ≤ Real.exp 4200000 := by
    have hh : (8 : ℝ) ≤ Real.exp 3899000 := by linarith [Real.add_one_le_exp 3899000]
    calc
      _ ≤ Real.exp 3899000 * Real.exp 301000 := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  have hreg' : 8 * Real.exp 301000 * L * coefficientMass I a ≤
      Real.exp 4200000 * F * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hc8.trans (le_mul_of_one_le_right (Real.exp_pos _).le hFK)) hL0.le) hA
    convert hh using 1 <;> ring
  have hc2 : (2 : ℝ) * Real.exp 4200000 ≤ Real.exp 4300000 := by
    have hh : (2 : ℝ) ≤ Real.exp 100000 := by linarith [Real.add_one_le_exp 100000]
    calc
      _ ≤ Real.exp 100000 * Real.exp 4200000 := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  rw [Finset.sum_add_distrib]
  apply (add_le_add hreg hexc).trans
  calc
    _ ≤ 2 * Real.exp 4200000 * F * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a := by linarith
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 (zero_le_one.trans hF))
          (sq_nonneg (1 + Real.log (2 * L)))) hL0.le) hA
      exact hh

/-- The actual full-spectrum growth-weighted column mass on the same closed carrier. -/
theorem closed_product_growthColumnMass_bound {U V P : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hP : 1 ≤ P)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ)) (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (S : ℝ), 1 / 4 ≤ S → SingleExchange.RadialGap N.pos S I hn0)
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : dyadicPairWindow U V, growthColumnMass (closedPairLevel q).pos T
      ((U * V) ^ (31 / 16 : ℝ) / P)
      (div_pos (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans_le hU) (zero_lt_one.trans_le hV)) _)
        (zero_lt_one.trans_le hP)) I a hn0) ≤
      Real.exp 4300000 * F * (1 + Real.log (2 * (U * V))) ^ 2 * (U * V) * coefficientMass I a := by
  have hU0 := zero_lt_one.trans_le hU
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  let Z := (U * V) ^ (31 / 16 : ℝ) / P
  have hZ : 0 < Z := div_pos (Real.rpow_pos_of_pos (mul_pos hU0 hV0) _) hP0
  apply (Finset.sum_le_sum (g := fun q : dyadicPairWindow U V =>
    Real.exp 301000 * (1 + P / (closedPairLevel q : ℝ)) * coefficientMass I a +
      exceptionalSurfaceMass (closedPairLevel q).pos T Z I a hn0) ?_).trans
    (closed_product_first_energy_bound hU hV hP hPL T hT I a hn0 hnPlo hnPhi hgap hF hdiv)
  intro q hq
  have hw := growthRootWeight_column_mass (closedPairLevel q).pos T hT Z hZ I
    (fun n => conj (a n)) hP0 hn0 hnPhi (hgap (closedPairLevel q) T hT)
  change growthColumnMass (closedPairLevel q).pos T Z hZ I a hn0 ≤ _ at hw
  simpa only [Complex.norm_conj, Complex.conj_conj, coefficientMass] using hw

end
end Erdos287.DIAverage
