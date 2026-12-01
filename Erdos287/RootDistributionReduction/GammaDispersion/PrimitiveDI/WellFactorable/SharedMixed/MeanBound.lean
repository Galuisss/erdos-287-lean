import Erdos287.RootDistributionReduction.GammaDispersion.MeanGlobal
import Erdos287.RootDistributionReduction.GammaDispersion.WindowL1
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedMixed.SquareMass
import Erdos287.RootDistributionReduction.GammaDispersion.MixedActualData
import Erdos287.RootDistributionReduction.GammaDispersion.Nonzero
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawUniform

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus actualDensityWeight actualPairCarrierRootWeight

theorem actualPairCarrierMean_shared_finite_l1_M26 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N M Y V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hY : 0 < Y)
    (f : ArithmeticFunction ℂ) (Jf : ℕ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ Jf)
    (hJf : Jf + 1 ≤ 3000000000000000000) (Aux T : Finset ℕ)
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hT : T ⊆ typeIWFCarrier N) (s : ℕ) (hs : 0 < s) (hsN : (s : ℝ) ≤ N ^ (3 : ℕ))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ)) (L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hVN : 2 * V ≤ N ^ (3 : ℕ)) (hMV : 4 * M * V ≤ 10 * Y)
    (H : Finset ℤ) (hH : ∀ h ∈ H, h ≠ 0) :
    let w := Y * N ^ (-typeISmoothingExponent)
    (∑ h ∈ H, ‖actualPairCarrierTermFrequency (A := A) (e := e) (S := Aux) (T := T) (short := s) (false, false) P hN f
      DICutoff.order DICutoff.order hM w L R (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection) h‖) ≤
      (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) := by
  dsimp only
  have hN0 := pos_of_M26_quarter_le hN
  let w := Y * N ^ (-typeISmoothingExponent)
  let B := N ^ (2 * typeISmoothingExponent + DITail.omega)
  let β := hbRawShortColumn U j a box selection
  let Q := fun i : ActualDensityRoot A e N Aux T s ↦ actualDensityModulus i
  let C := fun i : ActualDensityRoot A e N Aux T s ↦ actualPairCarrierRootWeight P hN f i
  let ψ := fun m n : ℕ ↦ pairProductSchwartz DICutoff.order DICutoff.order hM w L R w L R m n
  have hV0 : 0 ≤ 2 * V := (by positivity : 0 ≤ ∏ i, (2 : ℝ) ^ box (eHB i).val).trans hprod
  have hmn (m : ℕ) (hm : m ∈ Icc 1 ⌊2 * V⌋₊) (n : ℕ) (hn : n ∈ Icc 1 ⌊2 * V⌋₊) :
      M * ((m : ℝ) + n) ≤ 10 * Y := by
    have hmV : (m : ℝ) ≤ 2 * V := (by exact_mod_cast (mem_Icc.mp hm).2 : (m : ℝ) ≤ ⌊2 * V⌋₊).trans (Nat.floor_le hV0)
    have hnV : (n : ℝ) ≤ 2 * V := (by exact_mod_cast (mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊2 * V⌋₊).trans (Nat.floor_le hV0)
    nlinarith only [mul_le_mul_of_nonneg_left hmV hM.le, mul_le_mul_of_nonneg_left hnV hM.le, hMV]
  have hz (m : ℕ) (hm : m ∈ Icc 1 ⌊2 * V⌋₊) (n : ℕ) (hn : n ∈ Icc 1 ⌊2 * V⌋₊) :
      (∫ x : ℝ, ‖ψ m n x‖) ≤ M * B :=
    (pairProductSchwartz_mean_cost_M26 hN hM hY L R m n (hmn m hm n hn)).1
  have ht (m : ℕ) (hm : m ∈ Icc 1 ⌊2 * V⌋₊) (n : ℕ) (hn : n ∈ Icc 1 ⌊2 * V⌋₊) :
      M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ m n : ℝ → ℂ) x‖) ≤ M * B :=
    (pairProductSchwartz_mean_cost_M26 hN hM hY L R m n (hmn m hm n hn)).2
  have hroot : (∑ i, ‖C i‖ * totientDivisorSquare (Q i)) ≤ N ^ (5 * DITail.omega) / s := by
    have hh := actualSharedRootTotientSquareMass_M26 hN hD P hP f hf hJf hAux hT hs hsN
    rw [show (5 : ℝ) / (10 : ℝ) ^ 18 = 5 * DITail.omega by norm_num [DITail.omega]] at hh
    simpa only [C, Q, actualSharedRootTotientSquareMass] using hh
  have hβ := hbRawShortColumn_l1_M26 hN U j a box selection hk eHB hmax hVupper hprod hVN
  have hh := finite_root_pair_mean_l1 Q (fun i ↦ actualDensityResidue i) C (Icc 1 ⌊2 * V⌋₊) β ψ hM
    (by dsimp only [B]; positivity : 0 ≤ B) hz ht H hH
  change (∑ h ∈ H, ‖∑ i : ActualDensityRoot A e N Aux T s, ∑ z : ActualDensityRoot A e N Aux T s,
    C i * star (C z) * ∑ m ∈ Icc 1 ⌊2 * V⌋₊, ∑ n ∈ Icc 1 ⌊2 * V⌋₊,
      β m * star (β n) * pairDispersionFrequency (false, false) (ψ m n) (Q i) (Q z)
        (actualDensityResidue i) (actualDensityResidue z) m n h‖) ≤ _
  apply hh.trans
  have hroot2 := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (by dsimp only [totientDivisorSquare]; positivity)) hroot 2
  have hβ2 := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _) hβ 2
  have hp4 : (N ^ (5 * DITail.omega) / (s : ℝ)) ^ (2 : ℕ) = N ^ (10 * DITail.omega) / (s : ℝ) ^ 2 := by
    rw [div_pow, ← Real.rpow_mul_natCast hN0.le]; congr 2; ring
  have hp2 : (N ^ (2 * DITail.omega)) ^ (2 : ℕ) = N ^ (4 * DITail.omega) := by
    rw [← Real.rpow_mul_natCast hN0.le]; congr 1; ring
  have hpβ : (2 * V * N ^ (2 * DITail.omega)) ^ (2 : ℕ) = 4 * V ^ (2 : ℕ) * N ^ (4 * DITail.omega) := by
    rw [mul_pow, mul_pow, hp2]
    norm_num only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  have h80 : (80 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (80 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)
  calc
    _ ≤ 20 * B * (N ^ (5 * DITail.omega) / (s : ℝ)) ^ (2 : ℕ) * (2 * V * N ^ (2 * DITail.omega)) ^ (2 : ℕ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hroot2 (by dsimp only [B]; positivity)) hβ2 (by positivity) (by dsimp only [B]; positivity)
    _ = 80 * (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * (N ^ (2 * typeISmoothingExponent + DITail.omega) *
        N ^ (10 * DITail.omega) * N ^ (4 * DITail.omega)) := by rw [hp4, hpβ]; dsimp only [B]; ring
    _ = 80 * (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * N ^ (2 * typeISmoothingExponent + 15 * DITail.omega) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 2
      ring
    _ ≤ N ^ DITail.omega * (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * N ^ (2 * typeISmoothingExponent + 15 * DITail.omega) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h80 (div_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
    _ = _ := by
      rw [mul_assoc, mul_left_comm (N ^ DITail.omega) ((V ^ (2 : ℕ) / (s : ℝ) ^ 2)), ← Real.rpow_add hN0,
        show DITail.omega + (2 * typeISmoothingExponent + 15 * DITail.omega) =
          2 * typeISmoothingExponent + 16 * DITail.omega by ring]

theorem actualPairCarrierMean_shared_nonzero_M26 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N M Y V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hY : 0 < Y)
    (f : ArithmeticFunction ℂ) (Jf : ℕ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ Jf)
    (hJf : Jf + 1 ≤ 3000000000000000000) (Aux T : Finset ℕ)
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hT : T ⊆ typeIWFCarrier N) (s : ℕ) (hs : 0 < s) (hsN : (s : ℝ) ≤ N ^ (3 : ℕ))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ)) (L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hVN : 2 * V ≤ N ^ (3 : ℕ)) (hMV : 4 * M * V ≤ 10 * Y) :
    let w := Y * N ^ (-typeISmoothingExponent)
    ‖∑' h : ℤ, if h = 0 then 0 else actualPairCarrierTermFrequency
      (A := A) (e := e) (S := Aux) (T := T) (short := s) (false, false) P hN f
        DICutoff.order DICutoff.order hM w L R (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection) h‖ ≤
      (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) := by
  dsimp only
  let w := Y * N ^ (-typeISmoothingExponent)
  let F := actualPairCarrierTermFrequency (A := A) (e := e) (S := Aux) (T := T) (short := s) (false, false) P hN f
    DICutoff.order DICutoff.order hM w L R (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection)
  have hsum : Summable F := actualPairCarrierTermFrequency_summable (A := A) (e := e) (S := Aux) (T := T) (short := s) (false, false) P hN f
    DICutoff.order DICutoff.order hM w L R (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection)
  apply (norm_tsum_le_tsum_norm (summable_nonzero_frequency hsum).norm).trans
  apply Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
  intro H
  have he : (∑ h ∈ H, ‖if h = 0 then 0 else F h‖) =
      ∑ h ∈ H.filter (fun h : ℤ ↦ h ≠ 0), ‖F h‖ := by
    rw [sum_filter]
    apply sum_congr rfl
    intro h hh
    by_cases hz : h = 0 <;> simp [hz]
  rw [he]
  exact actualPairCarrierMean_shared_finite_l1_M26 A e hD hN hM hY f Jf hf hJf Aux T hAux hT s hs hsN P hP L R U j a box selection hk
    eHB hmax hVupper hprod hVN hMV _ (fun h hh ↦ (mem_filter.mp hh).2)

end

end Erdos287.PairPrimeMoment
