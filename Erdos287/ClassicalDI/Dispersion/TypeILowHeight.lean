import Erdos287.ClassicalDI.Payment.PowerSaving
import Erdos287.RootDistributionReduction.SingleRootPoisson
import Erdos287.DICutoff.Fourier
import Erdos287.RootDistributionReduction.ModerateTypeI.Poisson
import Erdos287.RootDistributionReduction.UnitShortBounds

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset MeasureTheory
open Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

/-- All nonzero first frequencies retain the decay in the natural height `q/M`. -/
theorem firstFourier_low_height {M q : ℝ} (hM : 0 < M) (hq : 0 < q)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (h : ℤ) (hh : h ≠ 0) :
    ‖𝓕 (DICutoff.schwartzPhi DICutoff.order) ((M / q) * h)‖ ≤
      5 * (16 * (DICutoff.order + 1 : ℝ) * (q / M)) ^ j := by
  have hratio : 0 < M / q := div_pos hM hq
  have hhabsZ : (1 : ℤ) ≤ |h| := by
    have hp : (0 : ℤ) < |h| := abs_pos.mpr hh
    omega
  have hhabs : (1 : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast hhabsZ
  have ht : (M / q) * (h : ℝ) ≠ 0 :=
    mul_ne_zero hratio.ne' (by exact_mod_cast hh)
  have hden : M / q ≤ |(M / q) * (h : ℝ)| := by
    rw [abs_mul, abs_of_pos hratio]
    exact le_mul_of_one_le_right hratio.le hhabs
  have hfrac : 16 * (DICutoff.order + 1 : ℝ) / |(M / q) * (h : ℝ)| ≤
      16 * (DICutoff.order + 1 : ℝ) * (q / M) := by
    calc
      _ ≤ 16 * (DICutoff.order + 1 : ℝ) / (M / q) :=
        div_le_div_of_nonneg_left (by positivity) hratio hden
      _ = _ := by field_simp
  apply (DICutoff.schwartzPhi_fourier_decay DICutoff.order j hj ht).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfrac j) (by norm_num)

theorem firstFourier_low_height_power {M q x a : ℝ} (hM : 0 < M) (hq : 0 < q)
    (hx : 1 ≤ x) (hheight : q / M ≤ x ^ (-a))
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (h : ℤ) (hh : h ≠ 0) :
    ‖𝓕 (DICutoff.schwartzPhi DICutoff.order) ((M / q) * h)‖ ≤
      (5 * (16 * (DICutoff.order + 1 : ℝ)) ^ j) * x ^ (-a * j) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ 5 * (16 * (DICutoff.order + 1 : ℝ) * (q / M)) ^ j :=
      firstFourier_low_height hM hq j hj h hh
    _ ≤ 5 * (16 * (DICutoff.order + 1 : ℝ) * x ^ (-a)) ^ j := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
      ring

theorem firstFourier_very_low_height {M q x : ℝ} (hM : 0 < M) (hq : 0 < q)
    (hx : 1 ≤ x) (hheight : q / M ≤ x ^ (-(1 / 100 : ℝ)))
    (h : ℤ) (hh : h ≠ 0) :
    ‖𝓕 (DICutoff.schwartzPhi DICutoff.order) ((M / q) * h)‖ ≤
      (5 * (16 * (DICutoff.order + 1 : ℝ)) ^ (1000 : ℕ)) * x ^ (-10 : ℝ) := by
  have he := firstFourier_low_height_power hM hq hx hheight 1000
    (by norm_num [DICutoff.order]) h hh
  norm_num at he ⊢
  exact he

theorem unitSingleCompletedRoot_norm_bound (q c : ℕ) [NeZero q]
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    ‖unitSingleCompletedRoot q c V β h‖ ≤ 2 * (q : ℝ) * ∑ v ∈ V, ‖β v‖ := by
  unfold unitSingleCompletedRoot
  calc
    _ ≤ ∑ u : (ZMod q)ˣ,
        ‖ZMod.stdAddChar ((h : ZMod q) * (u : ZMod q)) *
          unitCenteredShortProfile V β q ((c : ZMod q) * (↑u⁻¹ : ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ _u : (ZMod q)ˣ, 2 * ∑ v ∈ V, ‖β v‖ := by
      apply sum_le_sum
      intro u hu
      rw [norm_mul, Kloosterman.stdAddChar_norm, one_mul]
      exact unitCenteredShortProfile_norm_le _ _ _ _
    _ = (q.totient : ℝ) * (2 * ∑ v ∈ V, ‖β v‖) := by
      simp only [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ ≤ _ := by
      have ht : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
      exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring)

theorem unitSingleRootFrequency_low_height {M : ℝ} (hM : 0 < M)
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (h : ℤ) (hh : h ≠ 0) :
    ‖unitSingleRootFrequency M q c V β h‖ ≤
      10 * M * (16 * (DICutoff.order + 1 : ℝ) * ((q : ℝ) / M)) ^ j *
        ∑ v ∈ V, ‖β v‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  simp only [unitSingleRootFrequency, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hM, abs_of_pos hq, Complex.norm_natCast]
  calc
    _ ≤ (M / q * (5 * (16 * (DICutoff.order + 1 : ℝ) * ((q : ℝ) / M)) ^ j)) *
        (2 * (q : ℝ) * ∑ v ∈ V, ‖β v‖) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (firstFourier_low_height hM hq j hj h hh) (by positivity))
        (unitSingleCompletedRoot_norm_bound q c V β h) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

/-- A complete finite first-Poisson root family, with its original root L1 mass. -/
theorem firstRootFamily_low_height {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M : ℝ} (hM : 0 < M) (q : ℕ) [NeZero q] (c : ι → ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (F : Finset ℤ) (hF : ∀ h ∈ F, h ≠ 0)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) :
    ‖∑ a ∈ S, C a * ∑ h ∈ F, unitSingleRootFrequency M q (c a) V β h‖ ≤
      (∑ a ∈ S, ‖C a‖) * ((F.card : ℝ) * 10 * M *
        (16 * (DICutoff.order + 1 : ℝ) * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ S, ‖C a‖ *
        ∑ _h ∈ F, (10 * M * (16 * (DICutoff.order + 1 : ℝ) * ((q : ℝ) / M)) ^ j *
          ∑ v ∈ V, ‖β v‖) := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sum_le _ _).trans (sum_le_sum fun h hh =>
        unitSingleRootFrequency_low_height hM q (c a) V β j hj h (hF h hh))
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul]
      rw [← sum_mul]
      ring

end

end Erdos287.ClassicalDI.Dispersion
