import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Smooth
import Erdos287.RootDistributionReduction.HBLongUniform

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem hb_aux_beyondBV_double_smooth_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux : ℕ)
    (haux : aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hgood : aux ∈ combinedBVAuxiliaryLabels A e N hN)
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm (e (.inl 0)) T₀)
    (U₀ j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U₀ j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U₀ j).length B)
    (selection : Finset (Fin (HeathBrown.factors U₀ j).length)) (c d : ℕ)
    (huN : (2 : ℝ) ^ (c + 1) ≤ N ^ (3 : ℕ)) (hsN : (2 : ℝ) ^ (d + 1) ≤ N ^ (3 : ℕ))
    (f g : ArithmeticFunction ℂ) (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T V : Finset ℕ) (hT : ∀ r ∈ T, (r : ℝ) ≤ N ^ (3 : ℕ)) (β : ℕ → ℕ → ℂ) :
    (∑ s ∈ Ico (2 ^ d) (2 ^ (d + 1)), ∑ u ∈ Ico (2 ^ c) (2 ^ (c + 1)),
      (‖(dyadicArithmeticFactor (hbBoxLeft U₀ j box selection) c u : ℂ)‖ ^ 2 * ‖squarefreeArithmeticFactor g s‖ ^ 2) *
        ‖actualAuxUnitShortRow A e N hN
          (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
            (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f s)
          {aux} T V (β u) s u‖ ^ 2) ≤
      N ^ (6 / (10 : ℝ) ^ 18) *
        ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
          ∑ s ∈ Icc 0 ⌈5 * (2 : ℝ) ^ d⌉₊, DICutoff.phi DICutoff.order ((s : ℝ) / (2 : ℝ) ^ d) *
            smoothRowSquare ((2 : ℝ) ^ c) (fun u ↦
              actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) s) {aux} T V (β u) s u) := by
  have hN0 := pos_of_M26_quarter_le hN
  apply actualAuxUnitShortRow_beyondBV_double_smooth_M26 A e hN auxBlock mainBlock aux haux hgood f g
    (Ico (2 ^ d) (2 ^ (d + 1))) (Ico (2 ^ c) (2 ^ (c + 1))) T V hT β
    (fun u ↦ ‖(dyadicArithmeticFactor (hbBoxLeft U₀ j box selection) c u : ℂ)‖ ^ 2)
    (by positivity) (by positivity) (by positivity)
  · intro s hs
    have hlo : (2 : ℝ) ^ d ≤ s := by exact_mod_cast (mem_Ico.mp hs).1
    have hhi : (s : ℝ) < (2 : ℝ) ^ (d + 1) := by exact_mod_cast (mem_Ico.mp hs).2
    rw [pow_succ] at hhi
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hlo),
      (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hhi, pow_pos (by norm_num : (0 : ℝ) < 2) d])⟩
  · intro u hu
    have hlo : (2 : ℝ) ^ c ≤ u := by exact_mod_cast (mem_Ico.mp hu).1
    have hhi : (u : ℝ) < (2 : ℝ) ^ (c + 1) := by exact_mod_cast (mem_Ico.mp hu).2
    rw [pow_succ] at hhi
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hlo),
      (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hhi, pow_pos (by norm_num : (0 : ℝ) < 2) c])⟩
  · intros
    exact sq_nonneg _
  · intro s hs u hu
    have hs0 : 0 < s := (Nat.two_pow_pos d).trans_le (mem_Ico.mp hs).1
    have hu0 : 0 < u := (Nat.two_pow_pos c).trans_le (mem_Ico.mp hu).1
    have hs3 : (s : ℝ) ≤ N ^ (3 : ℕ) :=
      (show (s : ℝ) ≤ (2 : ℝ) ^ (d + 1) by exact_mod_cast (mem_Ico.mp hs).2.le).trans hsN
    have hu3 : (u : ℝ) ≤ N ^ (3 : ℕ) :=
      (show (u : ℝ) ≤ (2 : ℝ) ^ (c + 1) by exact_mod_cast (mem_Ico.mp hu).2.le).trans huN
    exact hb_long_weight_uniform_M26 A hD hN (e (.inl 0)) hB hT₀N hBT U₀ j hj hj4 box hbox selection c u s hu0 hu3 hs0 hs3 g hg

end

end Erdos287.PairPrimeMoment
