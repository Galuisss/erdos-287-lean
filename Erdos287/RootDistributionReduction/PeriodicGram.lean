import Erdos287.RootDistributionReduction.FiniteAddGroupMean
import Mathlib.Data.ZMod.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

local instance periodicGramLcmNeZero (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] : NeZero (Nat.lcm q₁ q₂) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩

theorem zmod_average_lift (q Q : ℕ) [NeZero q] [NeZero Q] (hqQ : q ∣ Q) (F : ZMod q → ℂ) :
    (Q : ℂ)⁻¹ * (∑ z : ZMod Q, F ((ZMod.castHom hqQ (ZMod q)) z)) =
      (q : ℂ)⁻¹ * ∑ z : ZMod q, F z := by
  have h := finite_add_group_surjective_mean
    (ZMod.castHom hqQ (ZMod q)).toAddMonoidHom (ZMod.castHom_surjective hqQ) F
  simp only [ZMod.card] at h
  convert h using 1

def periodicRootCorrelation (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (f : ZMod q₁ → ℂ) (g : ZMod q₂ → ℂ) : ℂ :=
  (Nat.lcm q₁ q₂ : ℂ)⁻¹ * ∑ z : ZMod (Nat.lcm q₁ q₂),
    f ((ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) z) *
      star (g ((ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) z))

theorem periodicRootCorrelation_lift (q₁ q₂ Q : ℕ) [NeZero q₁] [NeZero q₂] [NeZero Q]
    (h₁ : q₁ ∣ Q) (h₂ : q₂ ∣ Q) (f : ZMod q₁ → ℂ) (g : ZMod q₂ → ℂ) :
    periodicRootCorrelation q₁ q₂ f g = (Q : ℂ)⁻¹ * ∑ z : ZMod Q,
      f ((ZMod.castHom h₁ (ZMod q₁)) z) * star (g ((ZMod.castHom h₂ (ZMod q₂)) z)) := by
  have h := (zmod_average_lift (Nat.lcm q₁ q₂) Q (Nat.lcm_dvd h₁ h₂)
    (fun z ↦ f ((ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) z) *
      star (g ((ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) z)))).symm
  simpa only [periodicRootCorrelation, ← RingHom.comp_apply, ZMod.castHom_comp] using h

theorem periodicRootCorrelation_scalar (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (f : ZMod q₁ → ℂ) (g : ZMod q₂ → ℂ) (a b : ℂ) :
    periodicRootCorrelation q₁ q₂ (fun z ↦ a * f z) (fun z ↦ b * g z) =
      a * star b * periodicRootCorrelation q₁ q₂ f g := by
  simp only [periodicRootCorrelation, star_mul, mul_sum]
  apply sum_congr rfl
  intro z hz
  ring

/-- The actual pairwise lcm correlations form the Gram matrix on any
genuine common period, with its exact uniform density normalization. -/
theorem periodicGram_eq_average_sq {ι : Type*} (I : Finset ι) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (F : ∀ i, ZMod (q i) → ℂ) (Q : ℕ) [NeZero Q]
    (hQ : ∀ i, q i ∣ Q) :
    (∑ i ∈ I, ∑ j ∈ I, periodicRootCorrelation (q i) (q j) (F i) (F j)) =
      (Q : ℂ)⁻¹ * ∑ z : ZMod Q,
        ((‖∑ i ∈ I, F i ((ZMod.castHom (hQ i) (ZMod (q i))) z)‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let G := fun (i : ι) (z : ZMod Q) ↦ F i ((ZMod.castHom (hQ i) (ZMod (q i))) z)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, (Q : ℂ)⁻¹ * ∑ z : ZMod Q, G i z * star (G j z) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      exact periodicRootCorrelation_lift (q i) (q j) Q (hQ i) (hQ j) (F i) (F j)
    _ = (Q : ℂ)⁻¹ * ∑ z : ZMod Q, ∑ i ∈ I, ∑ j ∈ I, G i z * star (G j z) := by
      simp only [mul_sum]
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro z hz
      rw [← sum_mul_sum, ← star_sum]
      simpa only [Complex.normSq_eq_norm_sq, Complex.star_def] using
        Complex.mul_conj (∑ i ∈ I, G i z)

theorem periodicGram_nonneg {ι : Type*} (I : Finset ι) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (F : ∀ i, ZMod (q i) → ℂ) (Q : ℕ) [NeZero Q]
    (hQ : ∀ i, q i ∣ Q) :
    0 ≤ (∑ i ∈ I, ∑ j ∈ I, periodicRootCorrelation (q i) (q j) (F i) (F j)).re := by
  rw [periodicGram_eq_average_sq I q F Q hQ]
  have he : (Q : ℂ)⁻¹ * ∑ z : ZMod Q,
      ((‖∑ i ∈ I, F i ((ZMod.castHom (hQ i) (ZMod (q i))) z)‖ ^ 2 : ℝ) : ℂ) =
      (((Q : ℝ)⁻¹ * ∑ z : ZMod Q,
        ‖∑ i ∈ I, F i ((ZMod.castHom (hQ i) (ZMod (q i))) z)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast <;> rfl
  rw [he, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Q)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

end

end Erdos287.PairPrimeMoment
