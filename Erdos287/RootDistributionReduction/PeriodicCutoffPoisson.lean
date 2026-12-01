import Erdos287.RootDistributionReduction.SingleRootTail
import Erdos287.RootDistributionReduction.SmoothRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem cutoff_progression_finite_nat {M : ℝ} (hM : 0 < M) (q : ℕ) [NeZero q] (a : ℕ) :
    Poisson.progression (Poisson.rescale (DICutoff.schwartzPhi DICutoff.order) M hM.ne') q a =
      ∑ u ∈ Icc 0 ⌈5 * M⌉₊, if (u : ZMod q) = (a : ZMod q) then
        DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0 := by
  classical
  rw [sum_nat_Icc_eq_int_Icc]
  unfold Poisson.progression
  rw [tsum_eq_sum (s := Icc (0 : ℤ) (⌈5 * M⌉₊ : ℤ))]
  · apply sum_congr rfl
    intro u hu
    have hu0 := (mem_Icc.mp hu).1
    have hcast : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu0
    have hreal : (u.toNat : ℝ) = u := by exact_mod_cast hcast
    have hz : (u.toNat : ZMod q) = (u : ZMod q) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ZMod q)) hcast
    simp only [← ZMod.intCast_eq_intCast_iff, Poisson.rescale_apply, Int.cast_natCast, hreal, hz]
  · intro u hu
    split_ifs
    · have hn : ¬(0 ≤ u ∧ u ≤ (⌈5 * M⌉₊ : ℤ)) := fun hh ↦ hu (mem_Icc.mpr hh)
      rcases not_and_or.mp hn with hlo | hhi
      · have hu0 : (u : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hlo
        have hr : (u : ℝ) / M ≤ 1 / 2 := (div_le_iff₀ hM).mpr (by linarith)
        simp only [Poisson.rescale_apply, DICutoff.schwartzPhi_apply,
          DICutoff.phi_eq_zero_left hr, Complex.ofReal_zero]
      · have hceil : 5 * M ≤ (⌈5 * M⌉₊ : ℝ) := Nat.le_ceil _
        have huhi : (⌈5 * M⌉₊ : ℝ) < u := by exact_mod_cast lt_of_not_ge hhi
        have hr : 5 ≤ (u : ℝ) / M := (le_div_iff₀ hM).mpr (by linarith)
        simp only [Poisson.rescale_apply, DICutoff.schwartzPhi_apply,
          DICutoff.phi_eq_zero_right hr, Complex.ofReal_zero]
    · rfl

def periodicCutoffCount (M : ℝ) (q : ℕ) [NeZero q] (F : ZMod q → ℂ) : ℂ :=
  ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) * F (u : ZMod q)

theorem periodicCutoffCount_eq_progressions {M : ℝ} (hM : 0 < M)
    (q : ℕ) [NeZero q] (F : ZMod q → ℂ) :
    periodicCutoffCount M q F = ∑ z : ZMod q, F z *
      Poisson.progression (Poisson.rescale (DICutoff.schwartzPhi DICutoff.order) M hM.ne') q z.val := by
  classical
  simp_rw [cutoff_progression_finite_nat hM, mul_sum, ZMod.natCast_zmod_val]
  rw [sum_comm]
  unfold periodicCutoffCount
  apply sum_congr rfl
  intro u hu
  rw [sum_eq_single (u : ZMod q)]
  · simp only [ite_true, mul_comm]
  · intro z hz hne
    rw [ite_eq_right (Ne.symm hne), mul_zero]
  · simp

def periodicCutoffFrequency (M : ℝ) (q : ℕ) [NeZero q] (F : ZMod q → ℂ) (h : ℤ) : ℂ :=
  (M / (q : ℝ) : ℂ) * (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (q : ℝ)) * h) *
    ∑ z : ZMod q, ZMod.stdAddChar ((h : ZMod q) * z) * F z

theorem periodicCutoffCount_poisson {M : ℝ} (hM : 0 < M)
    (q : ℕ) [NeZero q] (F : ZMod q → ℂ) :
    periodicCutoffCount M q F = ∑' h : ℤ, periodicCutoffFrequency M q F h := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let g : ZMod q → ℤ → ℂ := fun z h ↦ F z * (M / (q : ℝ) : ℂ) *
    (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (q : ℝ)) * h) *
      ZMod.stdAddChar ((h : ZMod q) * z)
  have hg (z : ZMod q) : Summable (g z) := by
    have hs : Summable (fun h : ℤ ↦
        ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (q : ℝ)) * h)‖) := by
      simpa only [zero_add] using Poisson.summable_norm_affine
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 (M / (q : ℝ)) (div_pos hM hq).ne'
    apply Summable.of_norm
    simpa only [g, norm_mul, Kloosterman.stdAddChar_norm, mul_one, mul_assoc] using
      hs.mul_left (‖F z‖ * ‖(M / (q : ℝ) : ℂ)‖)
  calc
    _ = ∑ z : ZMod q, ∑' h : ℤ, g z h := by
      rw [periodicCutoffCount_eq_progressions hM]
      apply sum_congr rfl
      intro z hz
      rw [Poisson.progression_eq_tsum_affine _ (NeZero.pos q)]
      have hp := Poisson.tsum_rescaled_affine (DICutoff.schwartzPhi DICutoff.order) z.val hM hq
      simp_rw [fourier_nat_residue, ZMod.natCast_zmod_val] at hp
      simp only [Poisson.rescale_apply, Int.cast_natCast] at ⊢
      rw [hp]
      simp only [g, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
        ← tsum_mul_left, mul_assoc]
    _ = ∑' h : ℤ, ∑ z : ZMod q, g z h :=
      (Summable.tsum_finsetSum (fun z _ ↦ hg z)).symm
    _ = _ := by
      apply tsum_congr
      intro h
      simp only [g, periodicCutoffFrequency, mul_sum]
      apply sum_congr rfl
      intro z hz
      ring

end

end Erdos287.PairPrimeMoment
