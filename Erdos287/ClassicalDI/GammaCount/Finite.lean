import Erdos287.FactorableUpper.DyadicCover
import Erdos287.RootDistributionReduction.HBBoxLengths
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.ClassicalDI.GammaCount

noncomputable section

open Finset Erdos287.FactorableUpper Erdos287.PairPrimeMoment

attribute [local irreducible] Erdos287.sieveDimension Erdos287.M26

/-- Absolute multiplicities in the four terms of the actual HB identity. -/
def hbAbsoluteMass (S : Finset ℕ) (block : ℕ) : ℝ :=
  4 * (activeFactorBoxes S block 1).card +
  6 * (activeFactorBoxes S block 2).card +
  4 * (activeFactorBoxes S block 3).card +
  (activeFactorBoxes S block 4).card

theorem hbAbsoluteMass_nonneg (S : Finset ℕ) (block : ℕ) :
    0 ≤ hbAbsoluteMass S block := by
  unfold hbAbsoluteMass
  positivity

theorem dyadicSlices_card_le_count (S : Finset ℕ) {Y : ℝ}
    (hS : ∀ m ∈ S, (m : ℝ) ≤ Y) :
    (dyadicSlices S).card ≤ dyadicCount Y := by
  classical
  apply (card_le_card (t := range (dyadicCount Y)) ?_).trans_eq (card_range _)
  intro block hb
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hb
  exact mem_range.mpr (dyadicIndex_lt_count (hS m hm))

theorem hbAbsoluteMass_le_count (S : Finset ℕ) {Y : ℝ}
    (hS : ∀ m ∈ S, (m : ℝ) ≤ Y) (block : ℕ) :
    hbAbsoluteMass S block ≤ 15 * (dyadicCount Y : ℝ) ^ 8 := by
  have hsup : S.sup id ≤ ⌊Y⌋₊ := by
    apply Finset.sup_le
    intro m hm
    exact Nat.le_floor (hS m hm)
  have hbase : Nat.log 2 (S.sup id) + 1 ≤ dyadicCount Y :=
    Nat.add_le_add_right (Nat.log_mono_right hsup) 1
  have hc (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
      ((activeFactorBoxes S block j).card : ℝ) ≤ (dyadicCount Y : ℝ) ^ 8 := by
    exact_mod_cast (activeFactorBoxes_card_le S block j hj hj4).trans
      (Nat.pow_le_pow_left hbase 8)
  have h1 := hc 1 (by omega) (by omega)
  have h2 := hc 2 (by omega) (by omega)
  have h3 := hc 3 (by omega) (by omega)
  have h4 := hc 4 (by omega) (by omega)
  unfold hbAbsoluteMass
  linarith

/-- Three genuine dyadic carriers and all active HB boxes have a fixed log budget. -/
theorem dyadic_hb_triple_mass_polylog {N : ℝ}
    (hN : (Erdos287.M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (Main Aux Prime : Finset ℕ)
    (hMain : ∀ m ∈ Main, (m : ℝ) ≤ N ^ (10 : ℕ))
    (hAux : ∀ m ∈ Aux, (m : ℝ) ≤ N ^ (10 : ℕ))
    (hPrime : ∀ m ∈ Prime, (m : ℝ) ≤ N ^ (10 : ℕ)) :
    (∑ _mainBlock ∈ dyadicSlices Main,
      ∑ _auxBlock ∈ dyadicSlices Aux,
      ∑ primeBlock ∈ dyadicSlices Prime, hbAbsoluteMass Prime primeBlock) ≤
        (100 * Real.log N) ^ 12 := by
  classical
  let D := dyadicCount (N ^ (10 : ℕ))
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hNpow : N ≤ N ^ (10 : ℕ) := by
    calc
      N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = _ := Real.rpow_natCast N 10
  have hD : (D : ℝ) ≤ 100 * Real.log N := by
    have hh := dyadicCount_budget_M26 (hN.trans hNpow)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have hv := Real.log_nonneg hN1
    exact hh.trans (by nlinarith only [hv])
  have hMainD : ((dyadicSlices Main).card : ℝ) ≤ D := by
    exact_mod_cast dyadicSlices_card_le_count Main hMain
  have hAuxD : ((dyadicSlices Aux).card : ℝ) ≤ D := by
    exact_mod_cast dyadicSlices_card_le_count Aux hAux
  have hPrimeD : ((dyadicSlices Prime).card : ℝ) ≤ D := by
    exact_mod_cast dyadicSlices_card_le_count Prime hPrime
  have hmass (block : ℕ) : hbAbsoluteMass Prime block ≤ 15 * (D : ℝ) ^ 8 :=
    hbAbsoluteMass_le_count Prime hPrime block
  have hcount : (∑ _mainBlock ∈ dyadicSlices Main,
      ∑ _auxBlock ∈ dyadicSlices Aux,
      ∑ primeBlock ∈ dyadicSlices Prime, hbAbsoluteMass Prime primeBlock) ≤
        15 * (D : ℝ) ^ 11 := by
    calc
      _ ≤ ∑ _mainBlock ∈ dyadicSlices Main,
          ∑ _auxBlock ∈ dyadicSlices Aux,
          ∑ _primeBlock ∈ dyadicSlices Prime, 15 * (D : ℝ) ^ 8 := by
        exact sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => sum_le_sum (fun block _ => hmass block)))
      _ = ((dyadicSlices Main).card : ℝ) *
          (((dyadicSlices Aux).card : ℝ) * (((dyadicSlices Prime).card : ℝ) *
            (15 * (D : ℝ) ^ 8))) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * ((D : ℝ) * ((D : ℝ) * (15 * (D : ℝ) ^ 8))) := by
        gcongr
      _ = _ := by ring
  have h15 : (15 : ℝ) ≤ 100 * Real.log N := by
    have hv := one_le_log_of_M26_quarter_le hN
    linarith only [hv]
  calc
    _ ≤ 15 * (D : ℝ) ^ 11 := hcount
    _ ≤ (100 * Real.log N) * (100 * Real.log N) ^ 11 :=
      mul_le_mul h15 (pow_le_pow_left₀ (by positivity) hD 11) (by positivity) (by positivity)
    _ = _ := by ring

theorem dyadic_hb_triple_mass_le {N : ℝ}
    (hN : (Erdos287.M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (Main Aux Prime : Finset ℕ)
    (hMain : ∀ m ∈ Main, (m : ℝ) ≤ N ^ (10 : ℕ))
    (hAux : ∀ m ∈ Aux, (m : ℝ) ≤ N ^ (10 : ℕ))
    (hPrime : ∀ m ∈ Prime, (m : ℝ) ≤ N ^ (10 : ℕ)) :
    (∑ _mainBlock ∈ dyadicSlices Main,
      ∑ _auxBlock ∈ dyadicSlices Aux,
      ∑ primeBlock ∈ dyadicSlices Prime, hbAbsoluteMass Prime primeBlock) ≤
        N ^ (1 / (10 : ℝ) ^ 18) :=
  (dyadic_hb_triple_mass_polylog hN Main Aux Prime hMain hAux hPrime).trans
    (regular_polylog_budget_M26 hN (by norm_num : (12 : ℕ) ≤ 10 ^ 20))

end
end Erdos287.ClassicalDI.GammaCount
