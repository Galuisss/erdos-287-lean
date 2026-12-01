import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.Lengths

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem actual_HB_WF_source_coprime_prefix_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (WFU WFV : ℝ) (hWFU : 1 ≤ WFU) (hWFV : 1 ≤ WFV)
    (hUV : WFU * WFV = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2))
    (Y R : ℕ) (hYR : Y ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 10 * N)
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length (A.primeForm (e (.inl 0)) R))
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∑ m ∈ Icc 1 Y, hbProductAbsoluteWeight U j box selection m *
      ‖unitWFCoprimePoint A e N hN f g P ⌊WFU⌋₊ ⌊WFV⌋₊ m -
        unitWFCoprimePrefixPoint A e N hN f g P ⌊WFU⌋₊ ⌊WFV⌋₊
          ⌊N ^ typeISmoothingExponent⌋₊ ⌊N ^ (3 / 10 : ℝ)⌋₊ m‖) ≤ N ^ (1 - typeISmoothingExponent / 4) := by
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hcap := gammaWFSplit_lengths_le_square_M26 hN hWFU hWFV hUV
  have hcut := gammaWFSplit_common_divisor_cutoff_M26 hN hWFU hWFV hUV
  have hsquare : N ^ (2 : ℕ) ≤ N ^ (3 : ℕ) := by
    calc
      _ = 1 * N ^ (2 : ℕ) := by ring
      _ ≤ N * N ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hN1 (sq_nonneg _)
      _ = _ := by ring
  have hT : (⌊WFU⌋₊ : ℝ) ≤ N ^ (3 : ℕ) :=
    (Nat.floor_le (by linarith only [hWFU])).trans (hcap.1.trans hsquare)
  have hS : (⌊WFV⌋₊ : ℝ) ≤ N ^ (3 : ℕ) :=
    (Nat.floor_le (by linarith only [hWFV])).trans (hcap.2.trans hsquare)
  have hTS : ((⌊WFU⌋₊ * ⌊WFV⌋₊ : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
    calc
      _ = (⌊WFU⌋₊ : ℝ) * ⌊WFV⌋₊ := by push_cast; rfl
      _ ≤ WFU * WFV := mul_le_mul (Nat.floor_le (by linarith only [hWFU]))
        (Nat.floor_le (by linarith only [hWFV])) (Nat.cast_nonneg _) (by linarith only [hWFU])
      _ = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) := hUV
      _ ≤ N ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num [DispersionExponents.sieveLevel, sieveDelta])
      _ = _ := Real.rpow_natCast _ _
  exact actual_HB_WF_coprime_prefix_error_M26 A e hD hN f g hf hg P ⌊WFU⌋₊ ⌊WFV⌋₊ hT hS hTS
    Y ⌊N ^ (3 / 10 : ℝ)⌋₊ R hcut.1 hYR hRN hcut.2 U j hj hj4 box hbox selection

end

end Erdos287.PairPrimeMoment
