import Erdos287.RootDistributionReduction.ModerateTypeI.FourierMoment
import Erdos287.RootDistributionReduction.ModerateTypeI.LogLongProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform

def typeILogWeightedWindowSchwartz (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) : 𝓢(ℝ, ℂ) :=
  (((typeILogWindow_hasCompactSupport r hw hL hR).mul_left (f := fun s : ℝ ↦ s)).comp_left
    Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul (typeILogWindow_contDiff r w L R)))

@[simp] theorem typeILogWeightedWindowSchwartz_apply (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (s : ℝ) :
    typeILogWeightedWindowSchwartz r hw hL hR s = ((s * typeILongCutoff r w L R (Real.exp s) : ℝ) : ℂ) := rfl

theorem typeILogWeightedWindowSchwartz_mellin_inversion (r : ℕ) {w L R u : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hu : 0 < u) :
    ((Real.log u * typeILongCutoff r w L R u : ℝ) : ℂ) =
      ∫ t : ℝ, Complex.exp ((2 * Real.pi * (t * Real.log u) : ℝ) * Complex.I) *
        (𝓕 (typeILogWeightedWindowSchwartz r hw hL hR)) t := by
  let f := typeILogWeightedWindowSchwartz r hw hL hR
  have h := DFunLike.congr_fun (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) f) (Real.log u)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa only [RCLike.inner_apply, conj_trivial, smul_eq_mul, f, typeILogWeightedWindowSchwartz_apply,
    Real.exp_log hu, mul_assoc, mul_comm, mul_left_comm] using h.symm

theorem typeILogWeightedWindowSchwartz_derivative_zero_outside (r j : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) {s : ℝ} (hs : s ∉ Icc (Real.log L) (Real.log R)) :
    iteratedDeriv j (typeILogWeightedWindowSchwartz r hw hL hR : ℝ → ℂ) s = 0 := by
  have ht : tsupport (typeILogWeightedWindowSchwartz r hw hL hR : ℝ → ℂ) ⊆ Icc (Real.log L) (Real.log R) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    apply typeILogWindow_tsupport r hw hL hR
    apply subset_closure
    intro he
    exact hx (by change ((x * typeILogWindow r w L R x : ℝ) : ℂ) = 0; rw [he, mul_zero, Complex.ofReal_zero])
  have hn : s ∉ tsupport (typeILogWeightedWindowSchwartz r hw hL hR : ℝ → ℂ) := fun h ↦ hs (ht h)
  have hz : iteratedFDeriv ℝ j (typeILogWeightedWindowSchwartz r hw hL hR : ℝ → ℂ) s = 0 :=
    Function.notMem_support.mp (fun h ↦ hn (support_iteratedFDeriv_subset j h))
  rw [iteratedDeriv_eq_iteratedFDeriv, hz]
  rfl

private theorem iteratedDeriv_ofReal_weighted {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t ↦ (f t : ℂ)) = fun t ↦ ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt.ofReal_comp).deriv

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeILogWeightedWindowSchwartz_derivative_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M L R : ℕ) (hM : 0 < M) (hL : 0 < L) (hR : 0 < R)
    (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ)) (j : ℕ) (hj : j ≤ 30) (s : ℝ) :
    ‖iteratedDeriv j (typeILogWeightedWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) hM) (by exact_mod_cast hL) (by exact_mod_cast hR) : ℝ → ℂ) s‖ ≤
      N ^ ((j : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) := by
  change ‖iteratedDeriv j (fun x ↦ ((x * typeILogWindow DICutoff.order (typeILongWidth N M) L R x : ℝ) : ℂ)) s‖ ≤ _
  have hf : ContDiff ℝ ∞ (fun x ↦ x * typeILogWindow DICutoff.order (typeILongWidth N M) L R x) :=
    contDiff_id.mul (typeILogWindow_contDiff _ _ _ _)
  rw [iteratedDeriv_ofReal_weighted hf]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact typeILogLongProfile_derivative_M26 hN M hM L R hL hRM hRN j hj s

theorem typeILogWeightedWindowSchwartz_derivative_l1_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M L R : ℕ) (hM : 0 < M) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ)) (j : ℕ) (hj : j ≤ 30) :
    (∫ s : ℝ, ‖iteratedDeriv j (typeILogWeightedWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) hM) (by exact_mod_cast hL) (by exact_mod_cast hR) : ℝ → ℂ) s‖) ≤
      2 * N ^ ((j : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  let f := typeILogWeightedWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ)) (typeILongWidth_pos hN0 (M := M) hM)
    (by exact_mod_cast hL) (by exact_mod_cast hR)
  have hz : ∀ s : ℝ, s ∉ Icc (Real.log L) (Real.log R) → ‖iteratedDeriv j (f : ℝ → ℂ) s‖ = 0 := by
    intro s hs
    rw [typeILogWeightedWindowSchwartz_derivative_zero_outside _ j _ _ _ hs, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _s in Icc (Real.log L) (Real.log R), N ^ ((j : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) := by
      apply setIntegral_mono_on (schwartz_iteratedDeriv_integrable f j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro s hs
      exact typeILogWeightedWindowSchwartz_derivative_M26 hN M L R hM hL hR hRM hRN j hj s
    _ = (Real.log R - Real.log L) * N ^ ((j : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) := by
      simp [Real.log_le_log (show (0 : ℝ) < L by exact_mod_cast hL) (show (L : ℝ) ≤ R by exact_mod_cast hLR)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (typeILogWindow_log_length_le (by exact_mod_cast hL) (by exact_mod_cast hR) (by exact_mod_cast hratio)) (by positivity)

theorem typeILogWeightedWindowSchwartz_fourier_weighted12_l1_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M L R : ℕ) (hM : 0 < M) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ)) :
    (∫ t : ℝ, (1 + |t|) ^ 12 * ‖(𝓕 (typeILogWeightedWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) hM) (by exact_mod_cast hL) (by exact_mod_cast hR))) t‖) ≤
      N ^ ((14 : ℝ) * typeISmoothingExponent + 4 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let f := typeILogWeightedWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ)) (typeILongWidth_pos hN0 (M := M) hM)
    (by exact_mod_cast hL) (by exact_mod_cast hR)
  let A := 2 * N ^ ((14 : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18)
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hb (t : ℝ) : ‖(𝓕 f) t‖ ≤ A := by
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    have h0 := typeILogWeightedWindowSchwartz_derivative_l1_M26 hN M L R hM hL hR hLR hratio hRM hRN 0 (by norm_num)
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul, zero_add] at h0
    apply h0.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])
  have hw (t : ℝ) : |t| ^ 14 * ‖(𝓕 f) t‖ ≤ A := by
    apply (schwartz_fourier_weighted_bound f 14 t).trans
    simpa only [A, Nat.cast_ofNat] using
      typeILogWeightedWindowSchwartz_derivative_l1_M26 hN M L R hM hL hR hLR hratio hRM hRN 14 (by norm_num)
  have hc : (2 : ℝ) ^ 14 * Real.pi ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans (by linarith only [Real.pi_lt_four] : (2 : ℝ) ^ 14 * Real.pi ≤ 2 ^ 16)
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [log_scale_lower_M26 hN]
  calc
    _ ≤ (2 : ℝ) ^ 13 * A * Real.pi := schwartz_fourier_weighted12_l1_bound f hA0 hb hw
    _ ≤ N ^ ((14 : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by
      have hh := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hN0.le ((14 : ℝ) * typeISmoothingExponent + 3 / (10 : ℝ) ^ 18))
      dsimp only [A]
      nlinarith only [hh]
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
