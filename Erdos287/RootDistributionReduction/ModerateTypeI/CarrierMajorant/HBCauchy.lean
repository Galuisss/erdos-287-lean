import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.FiniteCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualBeyondBVRowBlock {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux U₀ j : ℕ) (box : Fin (HeathBrown.factors U₀ j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U₀ j).length)) (c d : ℕ)
    (f g : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℕ → ℂ) : ℂ :=
  ∑ s ∈ Ico (2 ^ d) (2 ^ (d + 1)), ∑ u ∈ Ico (2 ^ c) (2 ^ (c + 1)),
    squarefreeArithmeticFactor g s * (dyadicArithmeticFactor (hbBoxLeft U₀ j box selection) c u : ℂ) *
      actualAuxUnitShortRow A e N hN
        (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f s)
        {aux} T V (β u) s u

theorem actualBeyondBVRowBlock_cauchy {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux U₀ j : ℕ) (box : Fin (HeathBrown.factors U₀ j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U₀ j).length)) (c d : ℕ)
    (f g : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℕ → ℂ) :
    ‖actualBeyondBVRowBlock A e N hN auxBlock mainBlock aux U₀ j box selection c d f g T V β‖ ^ 2 ≤
      ((2 : ℝ) ^ d * (2 : ℝ) ^ c) *
        ∑ s ∈ Ico (2 ^ d) (2 ^ (d + 1)), ∑ u ∈ Ico (2 ^ c) (2 ^ (c + 1)),
          (‖(dyadicArithmeticFactor (hbBoxLeft U₀ j box selection) c u : ℂ)‖ ^ 2 * ‖squarefreeArithmeticFactor g s‖ ^ 2) *
            ‖actualAuxUnitShortRow A e N hN
              (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
                (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f s)
              {aux} T V (β u) s u‖ ^ 2 := by
  have hc (b : ℕ) : ((Ico (2 ^ b) (2 ^ (b + 1))).card : ℝ) = (2 : ℝ) ^ b := by
    simp only [Nat.card_Ico, pow_succ, Nat.mul_two, Nat.add_sub_cancel_left, Nat.cast_pow, Nat.cast_ofNat]
  have h := finite_product_cauchy (Ico (2 ^ d) (2 ^ (d + 1))) (Ico (2 ^ c) (2 ^ (c + 1)))
    (fun s u ↦ squarefreeArithmeticFactor g s * (dyadicArithmeticFactor (hbBoxLeft U₀ j box selection) c u : ℂ) *
      actualAuxUnitShortRow A e N hN
        (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f s)
        {aux} T V (β u) s u)
  simpa only [actualBeyondBVRowBlock, hc, norm_mul, mul_pow, mul_assoc, mul_left_comm, mul_comm] using h

theorem actualBeyondBVRowBlock_complete_c_majorant_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux : ℕ)
    (haux : aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hgood : aux ∈ combinedBVAuxiliaryLabels A e N hN)
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm (e (.inl 0)) T₀)
    (U₀ j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors U₀ j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U₀ j).length B)
    (selection : Finset (Fin (HeathBrown.factors U₀ j).length)) (c d : ℕ)
    (huN : (2 : ℝ) ^ (c + 1) ≤ N ^ (3 : ℕ)) (hsN : (2 : ℝ) ^ (d + 1) ≤ N ^ (3 : ℕ))
    (f g : ArithmeticFunction ℂ) (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T V : Finset ℕ) (hT : ∀ r ∈ T, (r : ℝ) ≤ N ^ (3 : ℕ)) (β : ℕ → ℕ → ℂ) :
    ‖actualBeyondBVRowBlock A e N hN auxBlock mainBlock aux U₀ j box selection c d f g T V β‖ ^ 2 ≤
      ((2 : ℝ) ^ d * (2 : ℝ) ^ c) * N ^ (6 / (10 : ℝ) ^ 18) *
        ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
          ∑ s ∈ Icc 0 ⌈5 * (2 : ℝ) ^ d⌉₊, DICutoff.phi DICutoff.order ((s : ℝ) / (2 : ℝ) ^ d) *
            smoothRowSquare ((2 : ℝ) ^ c) (fun u ↦
              actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) s) {aux} T V (β u) s u) := by
  have hm := mul_le_mul_of_nonneg_left
    (hb_aux_beyondBV_double_smooth_M26 A e hD hN auxBlock mainBlock aux haux hgood
      hB hT₀N hBT U₀ j hj hj4 box hbox selection c d huN hsN f g hg T V hT β)
    (show 0 ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ c by positivity)
  simpa only [mul_assoc] using
    (actualBeyondBVRowBlock_cauchy A e N hN auxBlock mainBlock aux U₀ j box selection c d f g T V β).trans hm

end

end Erdos287.PairPrimeMoment
