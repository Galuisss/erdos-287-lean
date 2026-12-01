import Erdos287.RootDistributionReduction.GeometricLogTest
import Erdos287.BesselTransform.MellinTwist

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory Finset
open scoped SchwartzMap FourierTransform ContDiff

theorem log_derivative_product_bound {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (u : ℝ)
    (hc : ∀ i ≤ 6, ‖iteratedDeriv i f u‖ ≤ C)
    (hd : ∀ i ≤ 6, ‖iteratedDeriv i g u‖ ≤ D) {j : ℕ} (hj : j ≤ 6) :
    ‖iteratedDeriv j (fun s ↦ f s * g s) u‖ ≤ 64 * C * D := by
  have hh := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hf hg u (by simp : (j : ℕ∞ω) ≤ ∞)
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
  apply hh.trans
  calc
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * C * D := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hc i (hij.trans hj)) (Nat.cast_nonneg _))
        (hd (j - i) (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = (2 : ℝ) ^ j * C * D := by
      rw [← sum_mul, ← sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := by
      have hp : (2 : ℝ) ^ j ≤ 64 := by
        convert pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj using 1 <;> norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hC) hD

private theorem iteratedDeriv_ofReal_exp_mul (A : ℝ) (j : ℕ) :
    iteratedDeriv j (fun u : ℝ ↦ ((A * Real.exp u : ℝ) : ℂ)) =
      fun u ↦ ((A * Real.exp u : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    exact (((Real.hasDerivAt_exp u).const_mul A).ofReal_comp).deriv

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem poissonLogProfile_derivative_bound_M26 {N Y A a u : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hY : 0 < Y)
    (hA : |A| * Real.exp 3 / Y ≤ N ^ (3 * DITail.omega))
    (ha : |a| * Real.exp 3 / Y ≤ N ^ (3 * DITail.omega))
    (hu : u ∈ Icc (-3 / 2 - Real.log Y) (3 - Real.log Y))
    {j : ℕ} (hj : j ≤ 6) :
    ‖iteratedDeriv j (poissonLogProfile DICutoff.order Y A a) u‖ ≤
      N ^ (24 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  let F : ℝ → ℂ := fun s ↦ DICutoff.schwartzPhi DICutoff.order (s + Real.log Y + 2)
  let G : ℝ → ℂ := fun s ↦ ((A * Real.exp s : ℝ) : ℂ)
  let H : ℝ → ℂ := fun s ↦ 𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * Real.exp s)
  have hF : ContDiff ℝ ∞ F :=
    ((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp
      ((contDiff_id.add contDiff_const).add contDiff_const)
  have hG : ContDiff ℝ ∞ G :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp)
  have hH : ContDiff ℝ ∞ H :=
    ((𝓕 (DICutoff.schwartzPhi DICutoff.order)).smooth ⊤).comp
      (contDiff_const.mul Real.contDiff_exp)
  have he : Real.exp u ≤ Real.exp 3 / Y := by
    apply (le_div_iff₀ hY).mpr
    rw [← Real.exp_log hY, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hu.2])
  have hlarge := fixed_large_log_derivative_constant_M26 hN
  have hc (i : ℕ) (hi : i ≤ 6) : ‖iteratedDeriv i F u‖ ≤ N ^ DITail.omega := by
    dsimp only [F]
    simp_rw [add_assoc]
    rw [iteratedDeriv_comp_add_const]
    apply (DICutoff.schwartzPhi_derivative_bound DICutoff.order i
      (hi.trans (by norm_num [DICutoff.order])) _).trans
    apply (pow_le_pow_right₀ (by norm_num [DICutoff.order] : (1 : ℝ) ≤ 16 * (DICutoff.order + 1 : ℝ)) hi).trans
    exact (by norm_num [DICutoff.order] : (16 * (DICutoff.order + 1 : ℝ)) ^ (6 : ℕ) ≤ 10 ^ 200).trans hlarge
  have hd (i : ℕ) (_hi : i ≤ 6) : ‖iteratedDeriv i G u‖ ≤ N ^ (3 * DITail.omega) := by
    rw [show G = (fun s : ℝ ↦ ((A * Real.exp s : ℝ) : ℂ)) from rfl,
      iteratedDeriv_ofReal_exp_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos u)]
    exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans (by simpa only [mul_div_assoc] using hA)
  have heH (i : ℕ) (hi : i ≤ 6) : ‖iteratedDeriv i H u‖ ≤ N ^ (19 * DITail.omega) := by
    have ha' : |a * Real.exp u| ≤ N ^ (3 * DITail.omega) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos u)]
      exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans (by simpa only [mul_div_assoc] using ha)
    have hh := cutoffFourier_log_derivative_power_budget_M26 hN
      (by norm_num [DITail.omega] : 0 ≤ 3 * DITail.omega) hi ha'
    convert hh using 1 <;> congr 1 <;> ring
  have hFG (i : ℕ) (hi : i ≤ 6) :
      ‖iteratedDeriv i (fun s ↦ F s * G s) u‖ ≤ 64 * N ^ DITail.omega * N ^ (3 * DITail.omega) :=
    log_derivative_product_bound hF hG (by positivity) (by positivity) u hc hd hi
  have hh := log_derivative_product_bound (hF.mul hG) hH (by positivity) (by positivity) u hFG heH hj
  change ‖iteratedDeriv j (fun s ↦ (F s * G s) * H s) u‖ ≤ _
  apply hh.trans
  have hconstant : (4096 : ℝ) ≤ N ^ DITail.omega := (by norm_num : (4096 : ℝ) ≤ 10 ^ 200).trans hlarge
  calc
    _ = 4096 * N ^ (23 * DITail.omega) := by
      rw [show 23 * DITail.omega = DITail.omega + 3 * DITail.omega + 19 * DITail.omega by ring,
        Real.rpow_add hN0, Real.rpow_add hN0]
      ring
    _ ≤ N ^ DITail.omega * N ^ (23 * DITail.omega) :=
      mul_le_mul_of_nonneg_right hconstant (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem poissonLogTest_derivativeBudget_M26 {N Y A a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hY : 100 * Real.exp 3 ≤ Y)
    (hA : |A| * Real.exp 3 / Y ≤ N ^ (3 * DITail.omega))
    (ha : |a| * Real.exp 3 / Y ≤ N ^ (3 * DITail.omega)) :
    BesselTransform.derivativeBudget (poissonLogTest DICutoff.order Y A a hY) ≤
      N ^ (25 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 3).trans_le hY
  let g := poissonLogTest DICutoff.order Y A a hY
  have hs : tsupport g.profile ⊆ Icc (-3 / 2 - Real.log Y) (3 - Real.log Y) :=
    closure_minimal (poissonLogProfile_support DICutoff.order Y A a) isClosed_Icc
  have hsD (j : ℕ) : tsupport (iteratedDeriv j g.profile) ⊆ tsupport g.profile := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
  have hi (j : ℕ) (hj : j ≤ 6) :
      (∫ u : ℝ, ‖iteratedDeriv j g.profile u‖) ≤ 5 * N ^ (24 * DITail.omega) := by
    have hz (u : ℝ) (hu : u ∉ Icc (-3 / 2 - Real.log Y) (3 - Real.log Y)) :
        ‖iteratedDeriv j g.profile u‖ = 0 := by
      have hh : iteratedDeriv j g.profile u = 0 := by
        by_contra hn
        exact hu (hs (hsD j (subset_tsupport _ hn)))
      rw [hh, norm_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc
      _ ≤ ∫ _u in Icc (-3 / 2 - Real.log Y) (3 - Real.log Y), N ^ (24 * DITail.omega) := by
        apply setIntegral_mono_on (g.iteratedDeriv_integrable j).norm.integrableOn
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        exact fun u hu ↦ poissonLogProfile_derivative_bound_M26 hN hY0 hA ha hu hj
      _ ≤ _ := by
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 3 - Real.log Y - (-3 / 2 - Real.log Y)), smul_eq_mul]
        nlinarith only [show 0 ≤ N ^ (24 * DITail.omega) by positivity]
  change (∑ j ∈ range 7, ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖) ≤ _
  apply (sum_le_sum (fun j hj ↦ hi j (by have hh := mem_range.mp hj; omega))).trans
  simp only [sum_const, card_range, nsmul_eq_mul]
  have hc : (35 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (35 : ℝ) ≤ 10 ^ 200).trans (fixed_large_log_derivative_constant_M26 hN)
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ N ^ (24 * DITail.omega) by positivity)
  calc
    _ = 35 * N ^ (24 * DITail.omega) := by ring
    _ ≤ N ^ DITail.omega * N ^ (24 * DITail.omega) := hh
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem poissonLogTest_mellinTwist_budget_M26 {N Y A a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hY : 100 * Real.exp 3 ≤ Y)
    (hA : |A| * Real.exp 3 / Y ≤ N ^ (3 * DITail.omega))
    (ha : |a| * Real.exp 3 / Y ≤ N ^ (3 * DITail.omega)) (t : ℝ) :
    BesselTransform.derivativeBudget ((poissonLogTest DICutoff.order Y A a hY).mellinTwist t) ≤
      N ^ (26 * DITail.omega) * (1 + |t|) ^ 6 := by
  have hN0 := pos_of_M26_quarter_le hN
  apply (BesselTransform.derivativeBudget_mellinTwist _ t).trans
  have hb := poissonLogTest_derivativeBudget_M26 hN hY hA ha
  have hc : (448 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (448 : ℝ) ≤ 10 ^ 200).trans (fixed_large_log_derivative_constant_M26 hN)
  have hbudget0 := BesselTransform.derivativeBudget_nonneg (poissonLogTest DICutoff.order Y A a hY)
  calc
    _ ≤ N ^ DITail.omega * (1 + |t|) ^ 6 * N ^ (25 * DITail.omega) := by gcongr
    _ = (N ^ DITail.omega * N ^ (25 * DITail.omega)) * (1 + |t|) ^ 6 := by ring
    _ = _ := by
      have he : N ^ DITail.omega * N ^ (25 * DITail.omega) = N ^ (26 * DITail.omega) := by
        rw [← Real.rpow_add hN0]; congr 1; ring
      rw [he]

end

end Erdos287.PairPrimeMoment
