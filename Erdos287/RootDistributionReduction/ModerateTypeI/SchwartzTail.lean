import Erdos287.RootDistributionReduction.ModerateTypeI.PeriodicSchwartz
import Erdos287.DITail.SquareTail
import Erdos287.DIPoisson.Truncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

theorem schwartz_iteratedDeriv_integrable (ψ : 𝓢(ℝ, ℂ)) (j : ℕ) :
    Integrable (iteratedDeriv j (ψ : ℝ → ℂ)) := by
  induction j generalizing ψ with
  | zero => exact ψ.integrable
  | succ j ih =>
    rw [iteratedDeriv_succ']
    change Integrable (iteratedDeriv j (SchwartzMap.derivCLM ℝ ℂ ψ : ℝ → ℂ))
    exact ih _

theorem schwartz_fourier_weighted_bound (ψ : 𝓢(ℝ, ℂ)) (j : ℕ) (t : ℝ) :
    |t| ^ j * ‖𝓕 ψ t‖ ≤ ∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖ := by
  have hphase : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hder : (2 * Real.pi * |t|) ^ j * ‖𝓕 ψ t‖ = ‖𝓕 (iteratedDeriv j (ψ : ℝ → ℂ)) t‖ := by
    rw [Real.fourier_iteratedDeriv (ψ.smooth ⊤ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun n hn ↦ schwartz_iteratedDeriv_integrable ψ n) (by simp), norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg, mul_assoc, SchwartzMap.fourier_coe]
  calc
    _ ≤ (2 * Real.pi * |t|) ^ j * ‖𝓕 ψ t‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply pow_le_pow_left₀ (abs_nonneg _)
      nlinarith only [hphase, abs_nonneg t]
    _ = _ := hder
    _ ≤ _ := Real.norm_fourier_le_integral_norm _ _

theorem schwartz_fourier_decay (ψ : 𝓢(ℝ, ℂ)) (j : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 ψ t‖ ≤ (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) / |t| ^ j := by
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr ht) j)).mpr
  simpa only [mul_comm] using schwartz_fourier_weighted_bound ψ j t

theorem periodicSchwartzFrequency_summable_norm (ψ : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) : Summable (fun h : ℤ ↦ ‖periodicSchwartzFrequency ψ q F h‖) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hs : Summable (fun h : ℤ ↦ ‖(𝓕 ψ) ((h : ℝ) / q)‖) := by
    simpa only [zero_add, div_eq_mul_inv, mul_comm] using
      Poisson.summable_norm_affine (𝓕 ψ) 0 (q : ℝ)⁻¹ (inv_ne_zero hq.ne')
  have hsum (h : ℤ) : ‖∑ z : ZMod q, ZMod.stdAddChar ((h : ZMod q) * z) * F z‖ ≤ ∑ z : ZMod q, ‖F z‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro z hz
    rw [norm_mul, Kloosterman.stdAddChar_norm, one_mul]
  let C : ℝ := (q : ℝ)⁻¹ * ∑ z : ZMod q, ‖F z‖
  have hbound (h : ℤ) : ‖periodicSchwartzFrequency ψ q F h‖ ≤ C * ‖(𝓕 ψ) ((h : ℝ) / q)‖ := by
    rw [periodicSchwartzFrequency, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (q : ℝ)⁻¹ * ‖(𝓕 ψ) ((h : ℝ) / q)‖ * ∑ z : ZMod q, ‖F z‖ :=
        mul_le_mul_of_nonneg_left (hsum h) (by positivity)
      _ = _ := by dsimp only [C]; ring
  exact Summable.of_nonneg_of_le (fun h ↦ norm_nonneg _) hbound (hs.mul_left C)

theorem periodicSchwartz_truncation_norm (ψ : 𝓢(ℝ, ℂ)) (Y q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) (H : ℕ) :
    ‖(∑ u ∈ Icc 0 Y, ψ u * F (u : ZMod q)) -
      ∑ h ∈ DIPoisson.finiteFrequencies H, periodicSchwartzFrequency ψ q F h‖ ≤
      ∑' h : {h : ℤ // H < h.natAbs}, ‖periodicSchwartzFrequency ψ q F h.val‖ := by
  classical
  rw [periodicSchwartz_poisson ψ Y q F hψ]
  let e : {h : ℤ // h ∉ DIPoisson.finiteFrequencies H} ≃ {h : ℤ // H < h.natAbs} :=
    Equiv.subtypeEquivRight (fun h ↦ by rw [DIPoisson.mem_finiteFrequencies, not_le])
  have he := e.tsum_eq (fun h ↦ periodicSchwartzFrequency ψ q F h.val)
  change (∑' h : {h : ℤ // h ∉ DIPoisson.finiteFrequencies H}, periodicSchwartzFrequency ψ q F h.val) =
    ∑' h : {h : ℤ // H < h.natAbs}, periodicSchwartzFrequency ψ q F h.val at he
  have hs := ((periodicSchwartzFrequency_summable_norm ψ q F).of_norm.sum_add_tsum_subtype_compl
    (DIPoisson.finiteFrequencies H)).symm
  rw [he] at hs
  rw [hs, add_sub_cancel_left]
  exact norm_tsum_le_tsum_norm ((periodicSchwartzFrequency_summable_norm ψ q F).subtype _)

theorem schwartz_fourier_tail_bound (ψ : 𝓢(ℝ, ℂ)) (j : ℕ) (hj : 2 ≤ j)
    {q H t : ℝ} (hq : 0 < q) (hH : 0 < H) (ht : H < |t|) :
    ‖(𝓕 ψ) (t / q)‖ ≤ (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) *
      (q / H) ^ j * H ^ 2 * (t ^ 2)⁻¹ := by
  have ht0 : t ≠ 0 := abs_pos.mp (hH.trans ht)
  have hta : 0 < |t| := abs_pos.mpr ht0
  have hi0 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖ := integral_nonneg (fun x ↦ norm_nonneg _)
  have hf := schwartz_fourier_decay ψ j (div_ne_zero ht0 hq.ne')
  rw [abs_div, abs_of_pos hq, div_pow] at hf
  have he : (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) / (|t| ^ j / q ^ j) =
      (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * (q / H) ^ j * (H / |t|) ^ j := by
    rw [div_pow, div_pow]
    field_simp
  rw [he] at hf
  apply hf.trans
  calc
    _ ≤ (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * (q / H) ^ j * (H / |t|) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (div_nonneg hH.le hta.le) ((div_le_one hta).mpr ht.le) hj) (by positivity)
    _ = _ := by simp only [div_pow, sq_abs]; ring

theorem periodicSchwartz_tail_bound (ψ : 𝓢(ℝ, ℂ)) (Y q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0)
    (j : ℕ) (hj : 2 ≤ j) {H : ℝ} (hH : 2 ≤ H) :
    ‖(∑ u ∈ Icc 0 Y, ψ u * F (u : ZMod q)) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊, periodicSchwartzFrequency ψ q F h‖ ≤
      4 * (q : ℝ)⁻¹ * (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) *
        ((q : ℝ) / H) ^ j * H * ∑ z : ZMod q, ‖F z‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hH0 : 0 < H := by linarith
  have hi0 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖ := integral_nonneg (fun x ↦ norm_nonneg _)
  let K := (q : ℝ)⁻¹ * (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) *
    ((q : ℝ) / H) ^ j * H ^ 2 * ∑ z : ZMod q, ‖F z‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hp (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖periodicSchwartzFrequency ψ q F h.val‖ ≤ K * ((h.val : ℝ) ^ 2)⁻¹ := by
    have ht : H < |(h.val : ℝ)| := by
      have ht' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt hH0.le).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using ht'
    have hsum : ‖∑ z : ZMod q, ZMod.stdAddChar ((h.val : ZMod q) * z) * F z‖ ≤ ∑ z : ZMod q, ‖F z‖ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro z hz
      rw [norm_mul, Kloosterman.stdAddChar_norm, one_mul]
    rw [periodicSchwartzFrequency, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    apply (mul_le_mul
      (mul_le_mul_of_nonneg_left (schwartz_fourier_tail_bound ψ j hj hq hH0 ht) (by positivity))
      hsum (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [K]
    ring
  have hs : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} ↦ ((h.val : ℝ) ^ 2)⁻¹) := by
    have hh : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    exact hh.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ‖periodicSchwartzFrequency ψ q F h.val‖ :=
      periodicSchwartz_truncation_norm ψ Y q F hψ _
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ) ^ 2)⁻¹ :=
      ((periodicSchwartzFrequency_summable_norm ψ q F).subtype _).tsum_le_tsum hp (hs.mul_left K)
    _ = K * ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ K * (4 / H) := mul_le_mul_of_nonneg_left (DITail.real_square_reciprocal_tail hH) hK
    _ = _ := by dsimp only [K]; field_simp

end

end Erdos287.PairPrimeMoment
