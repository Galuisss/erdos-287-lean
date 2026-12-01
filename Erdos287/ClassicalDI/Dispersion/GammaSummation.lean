import Erdos287.ClassicalDI.Dispersion.GammaBoxBounds
import Erdos287.ClassicalDI.Dispersion.GammaMass

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  rosserFamilyCoefficient codeModulus

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 2048

theorem finite_family_triple_norm_le {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (c : α → ℂ) (F : α → β → γ → δ → ℂ)
    (w : β → γ → δ → ℝ) (E : ℝ)
    (hF : ∀ a ∈ A, ∀ b ∈ B, ∀ z ∈ C, ∀ d ∈ D, ‖F a b z d‖ ≤ w b z d * E) :
    ‖∑ a ∈ A, c a * ∑ b ∈ B, ∑ z ∈ C, ∑ d ∈ D, F a b z d‖ ≤
      (∑ a ∈ A, ‖c a‖) * (∑ b ∈ B, ∑ z ∈ C, ∑ d ∈ D, w b z d) * E := by
  have hinner (a : α) (ha : a ∈ A) : ‖∑ b ∈ B, ∑ z ∈ C, ∑ d ∈ D, F a b z d‖ ≤
      (∑ b ∈ B, ∑ z ∈ C, ∑ d ∈ D, w b z d) * E := by
    calc
      _ ≤ ∑ b ∈ B, ∑ z ∈ C, ∑ d ∈ D, ‖F a b z d‖ := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro b hb
        apply (norm_sum_le _ _).trans
        exact sum_le_sum (fun z hz => norm_sum_le _ _)
      _ ≤ ∑ b ∈ B, ∑ z ∈ C, ∑ d ∈ D, w b z d * E :=
        sum_le_sum (fun b hb => sum_le_sum (fun z hz => sum_le_sum (fun d hd => hF a ha b hb z hz d hd)))
      _ = _ := by simp only [← sum_mul]
  calc
    _ ≤ ∑ a ∈ A, ‖c a‖ * ‖∑ b ∈ B, ∑ z ∈ C, ∑ d ∈ D, F a b z d‖ := by
      simpa only [norm_mul] using norm_sum_le A (fun a => c a * ∑ b ∈ B, ∑ z ∈ C, ∑ d ∈ D, F a b z d)
    _ ≤ ∑ a ∈ A, ‖c a‖ * ((∑ b ∈ B, ∑ z ∈ C, ∑ d ∈ D, w b z d) * E) :=
      sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (hinner a ha) (norm_nonneg _))
    _ = _ := by rw [← sum_mul]; ring

theorem canonicalGamma_prefix_power_bound (hbox : PowerGammaBoxBounds) {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (L R t : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R) :
    ‖canonicalGammaLargeUnitPrimeError A e N hN L R t‖ ≤ N ^ (1 - typeISmoothingExponent / 16) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  let Main := dyadicSlices (largeGammaCarrier N)
  let Aux := dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
  let Prime := dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t)
  let w : ℕ → ℕ → ℕ → ℝ := fun _ _ block =>
    1 + GammaCount.hbAbsoluteMass (Ioc (A.primeForm (e (.inl 0)) L) t) block
  let E := 2 * N ^ (1 - typeISmoothingExponent / 8)
  have hF (u : RosserFourierIndex N) (_hu : u ∈ (univ : Finset (RosserFourierIndex N)))
      (mainBlock : ℕ) (hm : mainBlock ∈ Main) (auxBlock : ℕ) (ha : auxBlock ∈ Aux)
      (block : ℕ) (hb : block ∈ Prime) :
      ‖gammaCellFour A e N hN (actualRhoFamilyWeight A e N hN L R u)
        (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t‖ ≤
          w mainBlock auxBlock block * E := by
    have hh := gamma_family_cell_bound hbox A e hD N hN L R t hNL hRN htt u mainBlock auxBlock block hm ha hb
    have hx := primeDyadicUpper_bounds_M0 A e hD hN hNL hRN htt hb
    have hx0 : 0 ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ) := Nat.cast_nonneg _
    have hs := spectral_power_le_smoothing_power hN1 hx0 hx.2
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (GammaCount.hbAbsoluteMass_nonneg _ _))
    linarith only [hs]
  have hsum := finite_family_triple_norm_le (univ : Finset (RosserFourierIndex N)) Main Aux Prime
    (rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N))
    (fun u mainBlock auxBlock block => gammaCellFour A e N hN (actualRhoFamilyWeight A e N hN L R u)
      (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t)
    w E hF
  rw [canonicalGammaLargeUnitPrimeError_eq_family_cells]
  apply hsum.trans
  have hmass := actual_gamma_index_mass_with_one_le A e hD hN L R t hRN htt
  calc
    _ ≤ N ^ (13 / (10 : ℝ) ^ 18) * E := mul_le_mul_of_nonneg_right hmass (by dsimp [E]; positivity)
    _ ≤ N ^ (13 / (10 : ℝ) ^ 18) *
        (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 - typeISmoothingExponent / 8)) := by
      dsimp [E]
      gcongr
      exact two_le_omega_power hN
    _ = N ^ (1 - typeISmoothingExponent / 8 + 14 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])

end
end Erdos287.ClassicalDI.Dispersion
