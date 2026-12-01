import Erdos287.RootDistributionReduction.UnitHBBZero
import Erdos287.RootDistributionReduction.PrincipalUnitWindow
import Erdos287.RootDistributionReduction.FullRowPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

def unitRootBZeroSum {α β : Type*} (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ)
    (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (V : Finset ℕ) (β₀ : ℕ → ℂ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
    unitBZeroSum M q₁ q₂ (c₁ a) (c₂ b) V V β₀ β₀
      ((DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0)

theorem finite_root_pair_norm_le {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (F : α → β → ℂ) (E : ℝ)
    (hF : ∀ a ∈ S, ∀ b ∈ T, ‖F a b‖ ≤ E) :
    ‖∑ a ∈ S, ∑ b ∈ T, C a * star (D b) * F a b‖ ≤
      (∑ a ∈ S, ‖C a‖) * (∑ b ∈ T, ‖D b‖) * E := by
  simpa only [sub_zero, mul_zero, sum_const_zero] using
    finite_pair_error_norm S T C D F (fun _ _ ↦ 0) E (fun a ha b hb ↦ by simpa using hF a ha b hb)

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualUnitRootPairBZero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂ then
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    unitRootBZeroSum (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₁ r₁ h.1.2.1)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₂ r₂ h.2.2.1)
      N M q₁ q₂
      (fun a ↦ canonicalPrimeResidue A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1)
      (fun a ↦ canonicalPrimeResidue A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1) V β
  else 0

/-- All signed lambda weights and both WF factors are included in this
actual canonical-root pair estimate. -/
theorem actualUnitRootPairBZero_hb_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M)
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N)
    (hBT : B ≤ A.primeForm (e (.inl 0)) T₀) (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (a q : ℕ) [NeZero q]
    (hshort : (2 : ℝ) ^ (a + 1) ≤ N ^ (3 / 10 : ℝ)) (m : ZMod q)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux₁ r₁ aux₂ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hrN₁ : (r₁ : ℝ) ≤ N ^ 3) (hrN₂ : (r₂ : ℝ) ≤ N ^ 3)
    (hlarge₁ : N ^ (49 / 100 : ℝ) ≤ (r₁ * short : ℕ))
    (hlarge₂ : N ^ (49 / 100 : ℝ) ≤ (r₂ * short : ℕ))
    (hmain₁ : ((r₁ * short : ℕ) : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (hmain₂ : ((r₂ * short : ℕ) : ℝ) ≤ N ^ (27 / 50 : ℝ)) :
    let V := Ico (2 ^ a) (2 ^ (a + 1))
    let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) *
      ZMod.stdAddChar (m * (v : ZMod q))
    ‖actualUnitRootPairBZero A e N hN f short aux₁ r₁ aux₂ r₂ M V β‖ ≤ N ^ (-17 / 100 : ℝ) := by
  classical
  dsimp only
  have hN0 := pos_of_M26_quarter_le hN
  by_cases h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂
  · unfold actualUnitRootPairBZero
    rw [dite_eq_left h]
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    have hq₁ : (q₁ : ℝ) ≤ N := (canonical_prime_modulus_le_small_power_M26 A e hD hN h.1.2.2.1 hmain₁).trans
      ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num : (11 / 20 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N))
    have hq₂ : (q₂ : ℝ) ≤ N := (canonical_prime_modulus_le_small_power_M26 A e hD hN h.2.2.2.1 hmain₂).trans
      ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num : (11 / 20 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N))
    have hl₁ : N ^ (49 / 100 : ℝ) ≤ q₁ := hlarge₁.trans (by
      exact_mod_cast (Nat.le_of_dvd (NeZero.pos q₁) (show r₁ * short ∣ q₁ from
        dvd_mul_of_dvd_right (dvd_mul_left (r₁ * short) _) _)))
    have hl₂ : N ^ (49 / 100 : ℝ) ≤ q₂ := hlarge₂.trans (by
      exact_mod_cast (Nat.le_of_dvd (NeZero.pos q₂) (show r₂ * short ∣ q₂ from
        dvd_mul_of_dvd_right (dvd_mul_left (r₂ * short) _) _)))
    unfold unitRootBZeroSum
    apply (finite_root_pair_norm_le _ _ _ _ _ (N ^ (-18 / 100 : ℝ)) ?_).trans
    · have hmass₁ := actual_retainedRootWFWeight_l1_M26 A _ e hN f hf aux₁ r₁ h.1.1 h.1.2.1 h.1.2.2.1 hr₁ hrN₁
      have hmass₂ := actual_retainedRootWFWeight_l1_M26 A _ e hN f hf aux₂ r₂ h.2.1 h.2.2.1 h.2.2.2.1 hr₂ hrN₂
      calc
        _ ≤ (N ^ (2 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18)) * N ^ (-18 / 100 : ℝ) := by gcongr
        _ = N ^ (4 / (10 : ℝ) ^ 18 - 18 / 100) := by
          rw [← Real.rpow_add (pos_of_M26_quarter_le hN), ← Real.rpow_add (pos_of_M26_quarter_le hN)]
          congr 1
          ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)
    · intro x hx y hy
      exact unitBZero_hb_short_M26 A e hD hN hM hB hT₀N hBT U j hj hj4 box hbox selection a q hshort m
        q₁ q₂ _ _ (canonicalPrimeResidue_coprime A _ e aux₁ (r₁ * short) x h.1.2.1 h.1.2.2.2.2.1 h.1.2.2.2.2.2 hx)
        (canonicalPrimeResidue_coprime A _ e aux₂ (r₂ * short) y h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 hy)
        hl₁ hl₂ hq₁ hq₂ _ (fun h hh ↦ ne_of_mem_erase hh)
  · simp only [actualUnitRootPairBZero, dite_eq_right h, norm_zero]
    positivity

end

end Erdos287.PairPrimeMoment
