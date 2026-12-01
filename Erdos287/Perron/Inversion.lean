import Erdos287.Perron.Moebius
import Erdos287.Perron.Contour
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Mellin inversion of genuinely weighted Möbius sums on the absolutely convergent line. -/

noncomputable section

open Complex Real MeasureTheory Set Filter

namespace Erdos287.Perron

/-- Weighted coefficient sums are the inverse Mellin integral of their Dirichlet series. -/
theorem hasSum_weighted_lSeries {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha : LSeriesSummable a 2)
    {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hf : MellinConvergent f 2) (hM : VerticalIntegrable (mellin f) 2)
    (hcont : ∀ y : ℝ, 0 < y → ContinuousAt f y) :
    HasSum (fun n : ℕ ↦ a n * f (n / x))
      (verticalIntegral (fun s ↦ (x : ℂ) ^ s * mellin f s * LSeries a s) 2) := by
  let z (t : ℝ) : ℂ := 2 + t * I
  let F (n : ℕ) (t : ℝ) : ℂ :=
    LSeries.term (a) (z t) n * (x : ℂ) ^ (z t) * mellin f (z t)
  have hz (t : ℝ) : (z t).re = 2 := by simp [z]
  have hMInt : Integrable (fun t : ℝ ↦ mellin f (z t)) := hM
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) := by
    have hterm : Continuous (fun t : ℝ ↦ LSeries.term (a) (z t) n) := by
      by_cases hn : n = 0
      · simpa [hn] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))
      simp_rw [LSeries.term_def₀ ha0]
      exact continuous_const.mul ((by fun_prop : Continuous (fun t : ℝ ↦ -(z t))).const_cpow
        (.inl (by exact_mod_cast hn)))
    have hxp : Continuous (fun t : ℝ ↦ (x : ℂ) ^ (z t)) :=
      (by fun_prop : Continuous z).const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))
    exact (hterm.mul hxp).aestronglyMeasurable.mul hMInt.aestronglyMeasurable
  have hF_le (n : ℕ) (t : ℝ) :
      ‖F n t‖ ≤ (x ^ (2 : ℕ) * ‖LSeries.term a 2 n‖) * ‖mellin f (z t)‖ := by
    have hterm : ‖LSeries.term a (z t) n‖ = ‖LSeries.term a 2 n‖ := by
      simp only [LSeries.norm_term_eq, hz, Complex.re_ofNat]
    dsimp [F]
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, hz, Real.rpow_two, hterm]
    exact le_of_eq (by ring)
  have hF_int (n : ℕ) : Integrable (F n) :=
    (hMInt.norm.const_mul (x ^ (2 : ℕ) * ‖LSeries.term a 2 n‖)).mono'
      (hF_meas n) (.of_forall (hF_le n))
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    have hsum : Summable (fun n : ℕ ↦ x ^ (2 : ℕ) * ‖LSeries.term a 2 n‖ *
        ∫ t : ℝ, ‖mellin f (z t)‖) := by
      exact (ha.norm.mul_left (x ^ (2 : ℕ))).mul_right (∫ t : ℝ, ‖mellin f (z t)‖)
    apply hsum.of_nonneg_of_le (fun n ↦ integral_nonneg fun t ↦ norm_nonneg (F n t))
    intro n
    rw [← integral_const_mul]
    exact integral_mono (hF_int n).norm (hMInt.norm.const_mul _) (hF_le n)
  have hcoeff (n : ℕ) : a n * f (n / x) =
      (1 / (2 * π) : ℂ) * ∫ t : ℝ, F n t := by
    by_cases hn : n = 0
    · simp [hn, ha0, F]
    have hnx : 0 < (n : ℝ) / x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
    have hF_eq : F n = (fun t : ℝ ↦ a n *
        ((((n : ℝ) / x : ℝ) : ℂ) ^ (-(z t)) * mellin f (z t))) := by
      funext t
      dsimp [F]
      rw [LSeries.term_def₀ ha0, ofReal_div,
        div_cpow_ofReal_nonneg n.cast_nonneg hx.le]
      simp only [ofReal_natCast, cpow_neg, div_eq_mul_inv, inv_inv]
      ring
    rw [hF_eq, integral_const_mul]
    have hInv := mellinInv_mellin_eq 2 f hnx hf hM (hcont _ hnx)
    rw [← hInv]
    simp only [mellinInv, Complex.real_smul, smul_eq_mul, ofReal_div, ofReal_mul,
      ofReal_ofNat, ofReal_one, z]
    ring
  have hsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).mul_left
    (1 / (2 * π) : ℂ)
  convert hsum using 1
  · exact funext hcoeff
  · rw [verticalIntegral_eq]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    change (x : ℂ) ^ (z t) * mellin f (z t) * LSeries a (z t) = ∑' n, F n t
    simp only [F]
    rw [tsum_mul_right, tsum_mul_right]
    change _ = LSeries (a) (z t) * (x : ℂ) ^ (z t) * mellin f (z t)
    ring

/-- Weighted Möbius sums are the inverse Mellin integral of `Mellin(f)/L` on `Re(s)=2`. -/
theorem hasSum_weighted_moebius {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hf : MellinConvergent f 2) (hM : VerticalIntegrable (mellin f) 2)
    (hcont : ∀ y : ℝ, 0 < y → ContinuousAt f y) :
    HasSum (fun n : ℕ ↦ moebiusTwist χ n * f (n / x))
      (verticalIntegral (fun s ↦ (x : ℂ) ^ s * mellin f s * (χ.LFunction s)⁻¹) 2) := by
  have ha0 : moebiusTwist χ 0 = 0 := by simp [moebiusTwist]
  have ha : LSeriesSummable (moebiusTwist χ) 2 :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ norm_moebiusTwist_le_one χ n) (by norm_num)
  have hsum := hasSum_weighted_lSeries ha0 ha hx hf hM hcont
  convert hsum using 1
  rw [verticalIntegral_eq, verticalIntegral_eq]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [LSeries_moebiusTwist_eq_inv χ (by simp)]

end Erdos287.Perron
