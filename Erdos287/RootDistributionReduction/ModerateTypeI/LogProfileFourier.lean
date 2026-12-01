import Erdos287.RootDistributionReduction.ModerateTypeI.LogProfileBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeILogWindowSchwartz_fourier_envelope_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) (t : ℝ) :
    ‖(𝓕 (typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR)) t‖ ≤
      4 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) / (1 + t ^ 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  let g := typeILogWindowSchwartz DICutoff.order (typeILongWidth_pos hN0 (M := Y) hY) hL hR
  have hb := typeILogWindowSchwartz_fourier_le_two DICutoff.order (typeILongWidth_pos hN0 (M := Y) hY) hL hR hLR hratio t
  have hw := typeILogWindowSchwartz_fourier_weighted_M26 hN Y hY hL hR hLR hratio hRY 2 (by norm_num) t
  norm_num only [Nat.cast_ofNat, sq_abs] at hw
  have hA : 1 ≤ N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by norm_num [typeISmoothingExponent])
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  by_cases ht : t ^ 2 ≤ 1
  · have hm := mul_le_mul hb (show 1 + t ^ 2 ≤ 2 by linarith only [ht]) (by positivity) (by norm_num)
    nlinarith only [hm, hA]
  · have hden : 1 + t ^ 2 ≤ 2 * t ^ 2 := by linarith only [lt_of_not_ge ht]
    have hm := mul_le_mul_of_nonneg_left hden (norm_nonneg ((𝓕 g) t))
    change ‖(𝓕 g) t‖ * (1 + t ^ 2) ≤ _
    change t ^ 2 * ‖(𝓕 g) t‖ ≤ _ at hw
    nlinarith only [hm, hw]

theorem typeILogWindowSchwartz_fourier_l1_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) :
    (∫ t : ℝ, ‖(𝓕 (typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR)) t‖) ≤
      N ^ (2 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  let g := typeILogWindowSchwartz DICutoff.order (typeILongWidth_pos hN0 (M := Y) hY) hL hR
  have h16 : (16 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  have hπ : 4 * Real.pi ≤ N ^ (1 / (10 : ℝ) ^ 18) := (by linarith only [Real.pi_lt_four] : 4 * Real.pi ≤ 16).trans h16
  calc
    _ ≤ ∫ t : ℝ, (4 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)) * (1 + t ^ 2)⁻¹ := by
      apply integral_mono_ae (𝓕 g : 𝓢(ℝ, ℂ)).integrable.norm (integrable_inv_one_add_sq.const_mul _)
      apply Filter.Eventually.of_forall
      intro t
      simpa only [div_eq_mul_inv] using typeILogWindowSchwartz_fourier_envelope_M26 hN Y hY hL hR hLR hratio hRY t
    _ = 4 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by
      have hh := mul_le_mul_of_nonneg_left hπ (Real.rpow_nonneg hN0.le (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18))
      nlinarith only [hh]
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem typeILogWindowSchwartz_fourier_weighted12_envelope_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) (t : ℝ) :
    (1 + |t|) ^ 12 * ‖(𝓕 (typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR)) t‖ ≤
      (2 : ℝ) ^ 14 * N ^ ((14 : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) / (1 + t ^ 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  let g := typeILogWindowSchwartz DICutoff.order (typeILongWidth_pos hN0 (M := Y) hY) hL hR
  have hb := typeILogWindowSchwartz_fourier_le_two DICutoff.order (typeILongWidth_pos hN0 (M := Y) hY) hL hR hLR hratio t
  have hw := typeILogWindowSchwartz_fourier_weighted_M26 hN Y hY hL hR hLR hratio hRY 14 (by norm_num) t
  norm_num only [Nat.cast_ofNat] at hw
  have hA : 1 ≤ N ^ ((14 : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by norm_num [typeISmoothingExponent])
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  change (1 + |t|) ^ 12 * ‖(𝓕 g) t‖ * (1 + t ^ 2) ≤ _
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, abs_nonneg t, sq_abs t]
    calc
      _ ≤ (2 : ℝ) ^ 12 * 2 * 2 := by gcongr <;> linarith only [ht, ht2]
      _ ≤ _ := by norm_num at ⊢; nlinarith only [hA]
  · have ht1 : 1 ≤ |t| := (lt_of_not_ge ht).le
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_abs t]
    calc
      _ ≤ (2 * |t|) ^ 12 * ‖(𝓕 g) t‖ * (2 * t ^ 2) := by gcongr <;> linarith only [ht1, ht2]
      _ = (2 : ℝ) ^ 13 * (|t| ^ 14 * ‖(𝓕 g) t‖) := by
        rw [mul_pow, show (14 : ℕ) = 12 + 2 by norm_num, pow_add, sq_abs]
        ring
      _ ≤ _ := by change _ ≤ (2 : ℝ) ^ 14 * _; change _ ≤ 2 * _ at hw; nlinarith only [hw]

theorem typeILogWindowSchwartz_fourier_weighted12_l1_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) :
    (∫ t : ℝ, (1 + |t|) ^ 12 * ‖(𝓕 (typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR)) t‖) ≤
      N ^ ((14 : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  let g := typeILogWindowSchwartz DICutoff.order (typeILongWidth_pos hN0 (M := Y) hY) hL hR
  let C := (2 : ℝ) ^ 14 * N ^ ((14 : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hk := integrable_inv_one_add_sq.const_mul C
  have hbound (t : ℝ) : (1 + |t|) ^ 12 * ‖(𝓕 g) t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    simpa only [C, div_eq_mul_inv] using typeILogWindowSchwartz_fourier_weighted12_envelope_M26 hN Y hY hL hR hLR hratio hRY t
  have hwint : Integrable (fun t : ℝ ↦ (1 + |t|) ^ 12 * ‖(𝓕 g) t‖) := by
    apply hk.mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbound t
  have hc : (2 : ℝ) ^ 14 * Real.pi ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans (by linarith only [Real.pi_lt_four] : (2 : ℝ) ^ 14 * Real.pi ≤ 2 ^ 16)
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [log_scale_lower_M26 hN]
  calc
    _ ≤ ∫ t : ℝ, C * (1 + t ^ 2)⁻¹ := integral_mono_ae hwint hk (Filter.Eventually.of_forall hbound)
    _ = C * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ N ^ ((14 : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by
      have hh := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hN0.le ((14 : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18))
      dsimp only [C]
      nlinarith only [hh]
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem typeILogWindowSchwartz_fourier_tail_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) :
    (∫ t : ℝ in {t : ℝ | N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) < |t|},
      ‖(𝓕 (typeILogWindowSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR)) t‖) ≤
      N ^ (-20 * typeISmoothingExponent) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let g := typeILogWindowSchwartz DICutoff.order (typeILongWidth_pos hN0 (M := Y) hY) hL hR
  let T := N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)
  let A := N ^ ((30 : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)
  have hT0 : 0 < T := Real.rpow_pos_of_pos hN0 _
  have hT1 : 1 ≤ T := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
  have hA0 : 0 < A := Real.rpow_pos_of_pos hN0 _
  have hp (t : ℝ) (ht : T < |t|) : ‖(𝓕 g) t‖ ≤ (4 * A / T ^ 28) * (1 + t ^ 2)⁻¹ := by
    have hw := typeILogWindowSchwartz_fourier_weighted_M26 hN Y hY hL hR hLR hratio hRY 30 (by norm_num) t
    norm_num only [Nat.cast_ofNat] at hw
    have htp : T ^ 28 ≤ |t| ^ 28 := pow_le_pow_left₀ hT0.le ht.le _
    have ht1 : 1 ≤ |t| := hT1.trans ht.le
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_abs t]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
    apply (le_div_iff₀ (pow_pos hT0 28)).mpr
    calc
      _ ≤ (2 * t ^ 2 * ‖(𝓕 g) t‖) * |t| ^ 28 :=
        mul_le_mul (by nlinarith only [ht2, norm_nonneg ((𝓕 g) t)]) htp (by positivity) (by positivity)
      _ = 2 * (|t| ^ 30 * ‖(𝓕 g) t‖) := by
        rw [show (30 : ℕ) = 2 + 28 by norm_num, pow_add, sq_abs]
        ring
      _ ≤ _ := by
        dsimp only [A]
        norm_num only [Nat.cast_ofNat] at ⊢
        nlinarith only [hw]
  have hπ : 4 * Real.pi ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans (by linarith only [Real.pi_lt_four] : 4 * Real.pi ≤ 16)
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  have hkernel := integrable_inv_one_add_sq.const_mul (4 * A / T ^ 28)
  calc
    _ ≤ ∫ t : ℝ in {t : ℝ | T < |t|}, (4 * A / T ^ 28) * (1 + t ^ 2)⁻¹ := by
      apply setIntegral_mono_on (𝓕 g : 𝓢(ℝ, ℂ)).integrable.norm.integrableOn hkernel.integrableOn
        (measurableSet_lt measurable_const (by fun_prop))
      intro t ht
      exact hp t ht
    _ ≤ ∫ t : ℝ, (4 * A / T ^ 28) * (1 + t ^ 2)⁻¹ :=
      setIntegral_le_integral hkernel (Filter.Eventually.of_forall (fun t ↦ by positivity))
    _ = (4 * A / T ^ 28) * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ (A / T ^ 28) * N ^ (1 / (10 : ℝ) ^ 18) := by
      have hh := mul_le_mul_of_nonneg_left hπ (by positivity : 0 ≤ A / T ^ 28)
      calc
        _ = (A / T ^ 28) * (4 * Real.pi) := by ring
        _ ≤ _ := hh
    _ = N ^ (((30 : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) -
        (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * 28 + 1 / (10 : ℝ) ^ 18) := by
      dsimp only [A, T]
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_sub hN0, ← Real.rpow_add hN0]
      congr 1
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])

end

end Erdos287.PairPrimeMoment
