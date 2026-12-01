import Erdos287.RootDistributionReduction.UnitDensityGram
import Mathlib.Algebra.GCDMonoid.Finset

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory

attribute [local irreducible] DICutoff.order

theorem unitFamilyDensity_nonneg_on_period {ι : Type*} (I : Finset ι) (q c : ι → ℕ)
    [∀ i, NeZero (q i)] (hc : ∀ i, (c i).Coprime (q i)) (C : ι → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (Q : ℕ) [NeZero Q] (hQ : ∀ i, q i ∣ Q) :
    0 ≤ (∑ i ∈ I, ∑ j ∈ I,
      C i * star (C j) * unitDoubleDensity M (q i) (q j) (c i) (c j) V V β β).re := by
  let Ψ : ℝ := ∫ x : ℝ, DICutoff.phi DICutoff.order x
  let E : ℝ := (Q : ℝ)⁻¹ * ∑ z : ZMod Q,
    ‖∑ i ∈ I, C i * unitShortColumn V β (q i) (c i)
      ((ZMod.castHom (hQ i) (ZMod (q i)) z).val)‖ ^ 2
  have hΨ : (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) = (Ψ : ℂ) := by
    simpa only [Ψ, DICutoff.schwartzPhi_apply] using
      (integral_complex_ofReal (f := DICutoff.phi DICutoff.order))
  have hΨ0 : 0 ≤ Ψ := integral_nonneg fun x ↦ (DICutoff.phi_bounds _ x).1
  have hE0 : 0 ≤ E := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Q)) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hE : (Q : ℂ)⁻¹ * ∑ z : ZMod Q,
      ((‖∑ i ∈ I, C i * unitShortColumn V β (q i) (c i)
        ((ZMod.castHom (hQ i) (ZMod (q i)) z).val)‖ ^ 2 : ℝ) : ℂ) = (E : ℂ) := by
    dsimp only [E]
    push_cast <;> rfl
  rw [unitFamilyDensity_eq_gram I q c hc C V β M Q hQ, hΨ, hE,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (mul_nonneg hM hΨ0) hE0

/-- Every finite genuine zero-mode root family has nonnegative real mass. -/
theorem unitFamilyDensity_nonneg {ι : Type*} [Fintype ι] (I : Finset ι) (q c : ι → ℕ)
    [∀ i, NeZero (q i)] (hc : ∀ i, (c i).Coprime (q i)) (C : ι → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ (∑ i ∈ I, ∑ j ∈ I,
      C i * star (C j) * unitDoubleDensity M (q i) (q j) (c i) (c j) V V β β).re := by
  classical
  let Q := (univ : Finset ι).lcm q
  letI : NeZero Q := ⟨lcm_ne_zero_iff.mpr (fun i hi ↦ NeZero.ne (q i))⟩
  exact unitFamilyDensity_nonneg_on_period I q c hc C V β hM Q (fun i ↦ dvd_lcm (mem_univ i))

end

end Erdos287.PairPrimeMoment
