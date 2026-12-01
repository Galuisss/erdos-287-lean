import Erdos287.RootDistributionReduction.ModerateTypeI.Poisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem schwartz_progression_finite_nat (ψ : 𝓢(ℝ, ℂ)) (Y q : ℕ) [NeZero q] (a : ℕ)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    Poisson.progression ψ q a =
      ∑ u ∈ Icc 0 Y, if (u : ZMod q) = (a : ZMod q) then ψ u else 0 := by
  classical
  rw [sum_nat_Icc_eq_int_Icc]
  unfold Poisson.progression
  rw [tsum_eq_sum (s := Icc (0 : ℤ) (Y : ℤ))]
  · apply sum_congr rfl
    intro u hu
    have hu0 := (mem_Icc.mp hu).1
    have hcast : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu0
    have hreal : (u.toNat : ℝ) = u := by exact_mod_cast hcast
    have hz : (u.toNat : ZMod q) = (u : ZMod q) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ZMod q)) hcast
    simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, hreal, hz]
  · intro u hu
    split_ifs
    · apply hψ
      have hn : ¬(0 ≤ u ∧ u ≤ (Y : ℤ)) := fun hh ↦ hu (mem_Icc.mpr hh)
      rcases not_and_or.mp hn with hlo | hhi
      · left
        exact_mod_cast lt_of_not_ge hlo
      · right
        exact_mod_cast lt_of_not_ge hhi
    · rfl

def periodicSchwartzFrequency (ψ : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) (h : ℤ) : ℂ :=
  (q : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / q) *
    ∑ z : ZMod q, ZMod.stdAddChar ((h : ZMod q) * z) * F z

theorem periodicSchwartz_poisson (ψ : 𝓢(ℝ, ℂ)) (Y q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 Y, ψ u * F (u : ZMod q)) =
      ∑' h : ℤ, periodicSchwartzFrequency ψ q F h := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hfinite : (∑ u ∈ Icc 0 Y, ψ u * F (u : ZMod q)) =
      ∑ z : ZMod q, F z * Poisson.progression ψ q z.val := by
    simp_rw [schwartz_progression_finite_nat ψ Y q _ hψ, mul_sum, ZMod.natCast_zmod_val]
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    rw [sum_eq_single (u : ZMod q)]
    · simp only [ite_true, mul_comm]
    · intro z hz hne
      rw [ite_eq_right (Ne.symm hne), mul_zero]
    · simp
  let g : ZMod q → ℤ → ℂ := fun z h ↦ F z * (q : ℂ)⁻¹ *
    (𝓕 ψ) ((h : ℝ) / q) * ZMod.stdAddChar ((h : ZMod q) * z)
  have hg (z : ZMod q) : Summable (g z) := by
    have hs : Summable (fun h : ℤ ↦ ‖(𝓕 ψ) ((h : ℝ) / q)‖) := by
      simpa only [zero_add, div_eq_mul_inv, mul_comm] using
        Poisson.summable_norm_affine (𝓕 ψ) 0 (q : ℝ)⁻¹ (inv_ne_zero hq.ne')
    apply Summable.of_norm
    simpa only [g, norm_mul, Kloosterman.stdAddChar_norm, mul_one, mul_assoc] using
      hs.mul_left (‖F z‖ * ‖(q : ℂ)⁻¹‖)
  calc
    _ = ∑ z : ZMod q, ∑' h : ℤ, g z h := by
      rw [hfinite]
      apply sum_congr rfl
      intro z hz
      rw [Poisson.progression_poisson ψ (NeZero.pos q)]
      simp only [Int.cast_natCast]
      simp_rw [fourier_nat_residue, ZMod.natCast_zmod_val]
      simp only [g, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
        ← tsum_mul_left, mul_assoc, Int.cast_natCast]
    _ = ∑' h : ℤ, ∑ z : ZMod q, g z h :=
      (Summable.tsum_finsetSum (fun z _ ↦ hg z)).symm
    _ = _ := by
      apply tsum_congr
      intro h
      simp only [g, periodicSchwartzFrequency, mul_sum]
      apply sum_congr rfl
      intro z hz
      ring

end

end Erdos287.PairPrimeMoment
