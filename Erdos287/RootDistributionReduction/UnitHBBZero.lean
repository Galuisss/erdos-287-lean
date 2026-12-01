import Erdos287.RootDistributionReduction.UnitBZeroBudget
import Erdos287.RootDistributionReduction.HBShortEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local instance] lcmNeZero
attribute [local irreducible] sieveDimension M26 DICutoff.order

/-- The actual short HB convolution, including its moving-window character,
pays the b=0 part for the two genuine large canonical moduli. -/
theorem unitBZero_hb_short_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M)
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N)
    (hBT : B ≤ A.primeForm (e (.inl 0)) T₀) (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (a q : ℕ) [NeZero q]
    (hshort : (2 : ℝ) ^ (a + 1) ≤ N ^ (3 / 10 : ℝ)) (m : ZMod q)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (hlarge₁ : N ^ (49 / 100 : ℝ) ≤ q₁) (hlarge₂ : N ^ (49 / 100 : ℝ) ≤ q₂)
    (hq₁ : (q₁ : ℝ) ≤ N) (hq₂ : (q₂ : ℝ) ≤ N)
    (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    let V := Ico (2 ^ a) (2 ^ (a + 1))
    let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) *
      ZMod.stdAddChar (m * (v : ZMod q))
    ‖unitBZeroSum M q₁ q₂ c₁ c₂ V V β β S‖ ≤ N ^ (-18 / 100 : ℝ) := by
  dsimp only
  let V := Ico (2 ^ a) (2 ^ (a + 1))
  let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) *
    ZMod.stdAddChar (m * (v : ZMod q))
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hV (v : ℕ) (hv : v ∈ V) : 0 < v ∧ (v : ℝ) < N ^ (3 / 10 : ℝ) := by
    exact ⟨(Nat.two_pow_pos a).trans_le (mem_Ico.mp hv).1,
      (show (v : ℝ) < (2 : ℝ) ^ (a + 1) by exact_mod_cast (mem_Ico.mp hv).2).trans_le hshort⟩
  have hcard : (V.card : ℝ) ≤ N ^ (3 / 10 : ℝ) :=
    positive_nat_finset_card_le V (Real.rpow_nonneg hN0.le _) (fun v hv ↦ ⟨(hV v hv).1, (hV v hv).2.le⟩)
  have hβ (v : ℕ) (hv : v ∈ V) : ‖β v‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
    rw [show β v = (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) *
      ZMod.stdAddChar (m * (v : ZMod q)) from rfl, norm_mul, Kloosterman.stdAddChar_norm, mul_one]
    exact hb_left_coefficient_uniform_M26 A hD hN _ hB hT₀N hBT U j hj hj4 box hbox selectionᶜ a v
      (hV v hv).1 ((hV v hv).2.le.trans (by
        simpa only [Real.rpow_natCast] using
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (3 / 10 : ℝ) ≤ (3 : ℕ))))
  have hVq (Q : ℕ) (hQ : N ^ (49 / 100 : ℝ) ≤ Q) (v : ℕ) (hv : v ∈ V) : v < Q := by
    exact_mod_cast ((hV v hv).2.trans_le ((Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : (3 / 10 : ℝ) ≤ 49 / 100)).trans hQ))
  have hL : (Nat.lcm q₁ q₂ : ℝ) ≤ N ^ 3 := by
    calc
      _ ≤ (q₁ : ℝ) * q₂ := by exact_mod_cast Nat.lcm_le_mul (NeZero.pos q₁) (NeZero.pos q₂)
      _ ≤ N * N := mul_le_mul hq₁ hq₂ (Nat.cast_nonneg _) hN0.le
      _ = N ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hN1 (by omega)
  exact unitBZero_short_energy_budget_M26 hN hM q₁ q₂ c₁ c₂ hc₁ hc₂ hlarge₁ hlarge₂ hL
    V V β β S hS (hVq q₁ hlarge₁) (hVq q₂ hlarge₂) hcard hcard hβ hβ

end

end Erdos287.PairPrimeMoment
