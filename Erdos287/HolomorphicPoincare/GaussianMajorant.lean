import Erdos287.HolomorphicPoincare.EndpointInfinity
import Erdos287.HolomorphicPoincare.NativeCuspDecay
import Erdos287.HolomorphicPoincare.ModularCellBound

/-! A common finite-domain majorant for all nonnegative Gaussian regularizations. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve Set Filter
open scoped MatrixGroups ModularForm Topology

lemma norm_groupedGaussianSeries_le {N n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (z : UpperHalfPlane) :
    ‖groupedGaussianSeries N n ε z‖ ≤ 1 + gaussianLineBudget n z.im * completionMass N n := by
  have hs := summable_norm_gaussianModulusBlock (N := N) hn hε z
  have hh := hs.tsum_le_tsum
    (fun q => norm_gaussianModulusBlock_le n hε z.im_pos q z le_rfl)
    ((summable_completionBudget_div_sq (N := N) hn).mul_left (gaussianLineBudget n z.im))
  rw [tsum_mul_left] at hh
  have ht := (norm_tsum_le_tsum_norm hs).trans hh
  unfold groupedGaussianSeries
  apply (norm_add_le _ _).trans
  apply add_le_add _ ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-ε / z.im) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) z.im_pos.le)
  exact (mul_le_mul (norm_seed_le_one n z) he (Real.exp_pos _).le (by norm_num)).trans_eq (by ring)

def gaussianPairingMajorant {N : ℕ} (n : ℕ) (f : Forms N 2) (z : UpperHalfPlane) : ℝ :=
  (1 + gaussianLineBudget n z.im * completionMass N n) * ‖f z‖ * z.im ^ 2

lemma gaussianPairingMajorant_nonneg {N : ℕ} (n : ℕ) (f : Forms N 2) (z : UpperHalfPlane) :
    0 ≤ gaussianPairingMajorant n f z := by
  unfold gaussianPairingMajorant gaussianLineBudget
  positivity [completionMass_nonneg N n]

lemma gaussianPairingMajorant_continuous {N : ℕ} (n : ℕ) (f : Forms N 2) :
    Continuous (gaussianPairingMajorant n f) := by
  have hf := (ModularFormClass.continuous f).norm
  have hz : ∀ z : UpperHalfPlane, z.im ≠ 0 := fun z => z.im_ne_zero
  unfold gaussianPairingMajorant gaussianLineBudget
  fun_prop (disch := aesop)

lemma norm_petersson_groupedGaussianSeries_le {N n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 ≤ ε) (f : Forms N 2) (z : UpperHalfPlane) :
    ‖petersson 2 (groupedGaussianSeries N n ε) f z‖ ≤ gaussianPairingMajorant n f z := by
  simp only [petersson, norm_mul, Complex.norm_conj, zpow_ofNat, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos z.im_pos, gaussianPairingMajorant]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_groupedGaussianSeries_le (N := N) hn hε z) (norm_nonneg (f z)))
    (sq_nonneg z.im)

lemma denom_one_bounds (a : SL(2, ℤ)) (z : UpperHalfPlane) (hx : |z.re| ≤ 1)
    (hy : 1 ≤ z.im) :
    1 ≤ ‖denom a z‖ ∧ ‖denom a z‖ ≤ cuspDenominatorConstant a 1 * z.im := by
  by_cases hc : a 1 0 = 0
  · have hd : a 1 1 ≠ 0 := by
      intro hd
      have he : (a : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := a.det_coe
      simp only [Matrix.det_fin_two, hc, hd, mul_zero, zero_mul, sub_zero] at he
      norm_num at he
    have hd1 : (1 : ℝ) ≤ |(a 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    have he : ‖denom a z‖ = |(a 1 1 : ℝ)| := by simp [ModularGroup.denom_apply, hc]
    rw [he]
    refine ⟨hd1, ?_⟩
    simp only [cuspDenominatorConstant, hc, Int.cast_zero, abs_zero, zero_mul, zero_add]
    nlinarith
  · obtain ⟨hl, hu⟩ := denom_verticalStrip_bounds a hc (by norm_num) z hx hy
    exact ⟨hy.trans hl, hu⟩

lemma gaussianPairingMajorant_slash_bound {N : ℕ} (n : ℕ) (f : Forms N 2)
    (a : SL(2, ℤ)) (z : UpperHalfPlane) (hx : |z.re| ≤ 1) (hy : 1 ≤ z.im) :
    gaussianPairingMajorant n f (a • z) ≤
      (1 + Real.pi * completionMass N n +
        4 * Real.pi ^ 2 * n * completionMass N n * cuspDenominatorConstant a 1 ^ 4 +
        6 * Real.pi * completionMass N n * cuspDenominatorConstant a 1 ^ 2) *
        (z.im ^ 3 * ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] a) z‖) := by
  let D := ‖denom a z‖
  let B := cuspDenominatorConstant a 1
  let M := completionMass N n
  obtain ⟨hl, hu⟩ := denom_one_bounds a z hx hy
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hl
  have hB : 0 ≤ B := by unfold B cuspDenominatorConstant; positivity
  have hM : 0 ≤ M := completionMass_nonneg N n
  have him : (a • z).im = z.im / D ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have hf : ‖f (a • z)‖ = D ^ 2 * ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] a) z‖ := by
    simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_ofNat, norm_mul, norm_inv, norm_pow]
    dsimp only [D]
    field_simp
  have he : gaussianPairingMajorant n f (a • z) =
      (z.im ^ 2 / D ^ 2 + Real.pi * M * z.im +
        4 * Real.pi ^ 2 * n * M * (D ^ 4 / z.im) + 6 * Real.pi * M * D ^ 2) *
          ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] a) z‖ := by
    unfold gaussianPairingMajorant gaussianLineBudget
    rw [him, hf]
    dsimp only [M]
    field_simp
    ring
  have hy3 : z.im ≤ z.im ^ 3 := by nlinarith [sq_nonneg (z.im - 1)]
  have hy23 : z.im ^ 2 ≤ z.im ^ 3 := by nlinarith [sq_nonneg z.im]
  have hfirst : z.im ^ 2 / D ^ 2 ≤ z.im ^ 3 :=
    (div_le_self (sq_nonneg z.im) (by nlinarith : 1 ≤ D ^ 2)).trans hy23
  have hpow2 : D ^ 2 ≤ B ^ 2 * z.im ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hD.le hu 2
  have hpow4 : D ^ 4 ≤ B ^ 4 * z.im ^ 4 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hD.le hu 4
  have hthird : D ^ 4 / z.im ≤ B ^ 4 * z.im ^ 3 := by
    apply (div_le_div_of_nonneg_right hpow4 z.im_pos.le).trans_eq
    field_simp
  have hsecond : D ^ 2 ≤ B ^ 2 * z.im ^ 3 :=
    hpow2.trans (mul_le_mul_of_nonneg_left hy23 (sq_nonneg B))
  rw [he]
  apply (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (add_le_add hfirst
      (mul_le_mul_of_nonneg_left hy3 (by positivity : 0 ≤ Real.pi * M)))
      (mul_le_mul_of_nonneg_left hthird (by positivity : 0 ≤ 4 * Real.pi ^ 2 * n * M)))
      (mul_le_mul_of_nonneg_left hsecond (by positivity : 0 ≤ 6 * Real.pi * M)))
    (norm_nonneg _)).trans_eq
  dsimp only [B, M]
  ring

end

end Erdos287.HolomorphicPoincare
