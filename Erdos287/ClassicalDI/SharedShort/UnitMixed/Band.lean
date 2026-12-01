import Erdos287.ClassicalDI.SharedShort.UnitMixed.MixedBound
import Erdos287.ClassicalDI.SharedShort.UnitMixed.MeanBound
import Erdos287.ClassicalDI.SharedShort.UnitMixed.Source
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedMixed.Scalar

namespace Erdos287.ClassicalDI.SharedShort.UnitMixed
noncomputable section
open Finset MeasureTheory PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux T : Finset ℕ} {s : ℕ}

theorem actualSharedNonSquareMass_band_M0 {k : ℕ}
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {M Y V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hM1 : 1 ≤ M) (hY : 0 < Y)
    (C : Finset ℕ) (S : ℕ) (hS : 0 < S) (hC : C ⊆ Icc 1 (2 * S))
    (hCS : ∀ s ∈ C, S ≤ s) (hsN : ∀ s ∈ C, (s : ℝ) ≤ N ^ (3 : ℕ))
    (f : ℕ → ArithmeticFunction ℂ) (Jf : ℕ)
    (hf : ∀ s ∈ C, ∀ r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ Jf)
    (hJf : Jf + 1 ≤ 3000000000000000000)
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ)) (L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hVN : 2 * V ≤ N ^ (3 : ℕ)) (hMV : 4 * M * V ≤ 10 * Y) :
    (∑ s ∈ C, actualSharedNonSquareMass (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
      P hN (f s) DICutoff.order DICutoff.order hM (Y * N ^ (-typeISmoothingExponent)) L R
      (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection)) ≤
      16 * V ^ 2 / (S : ℝ) * N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hQ1 : 1 ≤ N ^ (11 / 20 : ℝ) := Real.one_le_rpow (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by norm_num)
  let B := V ^ 2 * N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (s : ℕ) (hs : s ∈ C) :
      actualSharedNonSquareMass (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
        P hN (f s) DICutoff.order DICutoff.order hM (Y * N ^ (-typeISmoothingExponent)) L R
        (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection) ≤ 7 * B * (1 / (s : ℝ) ^ 2) := by
    have hs0 : 0 < s := hS.trans_le (hCS s hs)
    have hcut : 0 < M / N ^ (11 / 20 : ℝ) := div_pos hM (Real.rpow_pos_of_pos hN0 _)
    have htf := actualPairCarrierMixed_shared_M0 A e hD hN hM hM1 hY hcut
      (f s) Jf (hf s hs) hJf Aux T hAux hT s hs0 (hsN s hs) P hP L R (true, false) (Or.inl rfl)
      U j a box selection hk eHB hmax hVupper hprod hVN hMV
    have hft := actualPairCarrierMixed_shared_M0 A e hD hN hM hM1 hY hcut
      (f s) Jf (hf s hs) hJf Aux T hAux hT s hs0 (hsN s hs) P hP L R (false, true) (Or.inr rfl)
      U j a box selection hk eHB hmax hVupper hprod hVN hMV
    have hpp := actualPairCarrierMean_shared_nonzero_M0 A e hD hN hM hY
      (f s) Jf (hf s hs) hJf Aux T hAux hT s hs0 (hsN s hs) P hP L R
      U j a box selection hk eHB hmax hVupper hprod hVN hMV
    dsimp only at htf hft hpp
    rw [sharedMixed_balanced_cost hN0 hM] at htf hft
    have hpp' := hpp.trans (le_mul_of_one_le_right
      (by positivity : 0 ≤ V ^ 2 / (s : ℝ) ^ 2 * N ^ (2 * typeISmoothingExponent + 16 * DITail.omega)) hQ1)
    exact (add_le_add (add_le_add htf hft) hpp').trans_eq (by dsimp [B]; ring)
  calc
    _ ≤ ∑ s ∈ C, 7 * B * (1 / (s : ℝ) ^ 2) := sum_le_sum hpoint
    _ = 7 * B * ∑ s ∈ C, (1 : ℝ) / (s : ℝ) ^ 2 := (mul_sum _ _ _).symm
    _ ≤ 7 * B * (2 / (S : ℝ)) := mul_le_mul_of_nonneg_left
      (sharedMixed_short_inverse_square_sum C S hS hC hCS) (by positivity)
    _ ≤ 16 * B / (S : ℝ) := by
      have hSR : (0 : ℝ) < S := by exact_mod_cast hS
      apply (show 7 * B * (2 / (S : ℝ)) = 14 * B / S by ring).le.trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (14 : ℝ) ≤ 16) hB) hSR.le
    _ = _ := by dsimp [B]; ring

end
end Erdos287.ClassicalDI.SharedShort.UnitMixed
