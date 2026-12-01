import Erdos287.DIAverage.ColumnWeight
import Erdos287.SpectralProbe.TwoExchange.ProductAverage

/-! The original averaged first-column spectral energy, including the regular spectrum. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
open SpectralProbe.TwoExchange SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def growthColumnMass {N : ℕ} (hN : 0 < N) (T Z : ℝ) (hZ : 0 < Z)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∫ r, growthRootWeight (bandLaplacian hN T) Z hZ r ^ 2
    ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)

theorem product_growthColumnMass_bound {U V P : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hP : 1 ≤ P)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ))
    (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (S : ℝ), 1 / 4 ≤ S → SingleExchange.RadialGap N.pos S I hn0)
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l ∈ positiveSpectralWindow (U * V) ∪ positiveSpectralWindow (2 * (U * V)),
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ p ∈ positiveSpectralWindow U ×ˢ positiveSpectralWindow V,
      growthColumnMass (p.1 * p.2).pos T ((U * V) ^ (31 / 16 : ℝ) / P)
        (div_pos (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans_le hU) (zero_lt_one.trans_le hV)) _)
          (zero_lt_one.trans_le hP)) I a hn0) ≤
      Real.exp 4200000 * F * (1 + Real.log (2 * (U * V))) ^ 2 * (U * V) * coefficientMass I a := by
  let L := U * V
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hL0 : 0 < L := mul_pos hU0 hV0
  have hL : 1 ≤ L := by dsimp [L]; nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hPL' : P ≤ L := hPL.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (375 / 512 : ℝ) ≤ 1))
  let Z := L ^ (31 / 16 : ℝ) / P
  have hZ : 0 < Z := div_pos (Real.rpow_pos_of_pos hL0 _) hP0
  let A := coefficientMass I a
  have hA : 0 ≤ A := coefficientMass_nonneg I a
  let S := positiveSpectralWindow U ×ˢ positiveSpectralWindow V
  have hpoint (p : ℕ+ × ℕ+) (hp : p ∈ S) :
      growthColumnMass (p.1 * p.2).pos T Z hZ I a hn0 ≤
        2 * Real.exp 301000 * A + exceptionalSurfaceMass (p.1 * p.2).pos T Z I a hn0 := by
    have hm := product_spectral_windows_mem hU0 hV0 p hp
    have hlevel : L ≤ ((p.1 * p.2 : ℕ+) : ℝ) := by
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ((mem_positiveSpectralWindow_real _ _).mp hm).1.le
      · have hh := ((mem_positiveSpectralWindow_real _ _).mp hm).1
        dsimp only [L]
        linarith
    have hN0 : (0 : ℝ) < ((p.1 * p.2 : ℕ+) : ℝ) := by exact_mod_cast (p.1 * p.2).pos
    have hratio : 1 + P / ((p.1 * p.2 : ℕ+) : ℝ) ≤ 2 := by
      have hh := (div_le_one hN0).mpr (hPL'.trans hlevel)
      linarith
    have hw := growthRootWeight_column_mass (p.1 * p.2).pos T hT Z hZ I
      (fun n => conj (a n)) hP0 hn0 hnPhi (hgap (p.1 * p.2) T hT)
    change growthColumnMass (p.1 * p.2).pos T Z hZ I a hn0 ≤ _ at hw
    simp only [Complex.norm_conj, Complex.conj_conj] at hw
    apply hw.trans
    apply add_le_add _ le_rfl
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (Real.exp_pos 301000).le) hA
    convert hh using 1 <;> dsimp only [A, coefficientMass] <;> ring
  have hcard (C : ℝ) (hC : 0 ≤ C) : ((positiveSpectralWindow C).card : ℝ) ≤ 2 * C := by
    simpa only [positiveSpectralWindow, Finset.card_map, Finset.card_attach] using spectralLevelWindow_card_le hC
  have hcardS : (S.card : ℝ) ≤ 4 * L := by
    have hh := mul_le_mul (hcard U hU0.le) (hcard V hV0.le)
      (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 * U)
    calc
      _ = ((positiveSpectralWindow U).card : ℝ) * ((positiveSpectralWindow V).card : ℝ) := by
        simp only [S, Finset.card_product, Nat.cast_mul]
      _ ≤ (2 * U) * (2 * V) := hh
      _ = _ := by dsimp [L]; ring
  have hexc := product_exceptional_mass_two_exchange_bound hU hV hP hPL T hT I a hn0 hnPlo hnPhi hgap
    (zero_le_one.trans hF) hdiv
  have hK : 1 ≤ 1 + Real.log (2 * L) := by linarith [Real.log_nonneg (show 1 ≤ 2 * L by linarith)]
  have hFK : 1 ≤ F * (1 + Real.log (2 * L)) ^ 2 := by
    have hs : 1 ≤ (1 + Real.log (2 * L)) ^ 2 := one_le_pow₀ hK
    exact hF.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hs (zero_le_one.trans hF))
  have hc8 : (8 : ℝ) * Real.exp 301000 ≤ Real.exp 4100000 := by
    have hh : (8 : ℝ) ≤ Real.exp 3799000 := by linarith [Real.add_one_le_exp 3799000]
    calc
      _ ≤ Real.exp 3799000 * Real.exp 301000 := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  have hreg : 8 * Real.exp 301000 * L * A ≤
      Real.exp 4100000 * F * (1 + Real.log (2 * L)) ^ 2 * L * A := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hc8.trans (le_mul_of_one_le_right (Real.exp_pos _).le hFK)) hL0.le) hA
    convert hh using 1 <;> ring
  have hc2 : (2 : ℝ) * Real.exp 4100000 ≤ Real.exp 4200000 := by
    have hh : (2 : ℝ) ≤ Real.exp 100000 := by linarith [Real.add_one_le_exp 100000]
    calc
      _ ≤ Real.exp 100000 * Real.exp 4100000 := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  calc
    _ ≤ ∑ p ∈ S, (2 * Real.exp 301000 * A + exceptionalSurfaceMass (p.1 * p.2).pos T Z I a hn0) :=
      Finset.sum_le_sum hpoint
    _ = (S.card : ℝ) * (2 * Real.exp 301000 * A) + ∑ p ∈ S, exceptionalSurfaceMass (p.1 * p.2).pos T Z I a hn0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * Real.exp 301000 * L * A +
        Real.exp 4100000 * F * (1 + Real.log (2 * L)) ^ 2 * L * A := by
      apply add_le_add _ hexc
      have hh := mul_le_mul_of_nonneg_right hcardS (show 0 ≤ 2 * Real.exp 301000 * A by positivity)
      convert hh using 1 <;> ring
    _ ≤ 2 * Real.exp 4100000 * F * (1 + Real.log (2 * L)) ^ 2 * L * A := by linarith
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 (zero_le_one.trans hF))
          (sq_nonneg (1 + Real.log (2 * L)))) hL0.le) hA
      exact hh

end
end Erdos287.DIAverage
