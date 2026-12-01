import Erdos287.ClassicalDI.GammaCount.All
import Erdos287.ClassicalDI.Dispersion.GammaPayment
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaFamilyCounts

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  rosserFamilyCoefficient codeModulus

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 2048

theorem positive_dyadic_card_le {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ N ^ (10 : ℕ)) :
    ((dyadicSlices S).card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  apply typeIFirst_dyadic_subset_card_budget_M26 (Threshold.legacy_quarter_le hN) S
    (K := ⌊N ^ (10 : ℕ)⌋₊)
  · intro m hm
    exact mem_Icc.mpr ⟨(hS m hm).1, Nat.le_floor (hS m hm).2⟩
  · exact Nat.floor_le (by positivity)

theorem actual_gamma_index_mass_with_one_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)] (L R t : ℕ)
    (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R) :
    (∑ u : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N) u‖) *
      (∑ _mainBlock ∈ dyadicSlices (largeGammaCarrier N),
      ∑ _auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support),
      ∑ primeBlock ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
        (1 + GammaCount.hbAbsoluteMass (Ioc (A.primeForm (e (.inl 0)) L) t) primeBlock)) ≤
          N ^ (13 / (10 : ℝ) ^ 18) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  let Main := largeGammaCarrier N
  let Aux := retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support
  let Prime := Ioc (A.primeForm (e (.inl 0)) L) t
  have hp (r : ℝ) (hr : r ≤ 10) : N ^ r ≤ N ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast N 10]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hr
  have hm : ((dyadicSlices Main).card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply positive_dyadic_card_le hN
    intro q hq
    have hh := largeGammaCarrier_bounds hN0 hq
    exact ⟨hh.1, hh.2.trans (hp _ (by norm_num [bs, δ]))⟩
  have ha : ((dyadicSlices Aux).card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply positive_dyadic_card_le hN
    intro aux haux
    have hh := retainedLabelCarrier_actual_bounds e
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) haux
    exact ⟨hh.1, hh.2.trans (hp _ (by norm_num [δ]))⟩
  have hpr : ((dyadicSlices Prime).card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply positive_dyadic_card_le hN
    intro m hm
    have hmem := mem_Ioc.mp hm
    have hmr : (m : ℝ) ≤ A.primeForm (e (.inl 0)) R := by exact_mod_cast hmem.2.trans htt
    exact ⟨by omega, hmr.trans ((primeForm_endpoint_bounds A hD hN _ hRN).trans (hp _ (by norm_num)))⟩
  have hcount : (∑ _mainBlock ∈ dyadicSlices Main, ∑ _auxBlock ∈ dyadicSlices Aux,
      ∑ _primeBlock ∈ dyadicSlices Prime, (1 : ℝ)) ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
    simp only [sum_const, nsmul_eq_mul, mul_one]
    calc
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  have hHB := GammaCount.actual_gamma_dyadic_hb_mass_le A e hD hN L R t hRN htt
  have hHB' : (∑ _mainBlock ∈ dyadicSlices Main, ∑ _auxBlock ∈ dyadicSlices Aux,
      ∑ primeBlock ∈ dyadicSlices Prime, GammaCount.hbAbsoluteMass Prime primeBlock) ≤
        N ^ (3 / (10 : ℝ) ^ 18) := hHB.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hmass : (∑ _mainBlock ∈ dyadicSlices Main, ∑ _auxBlock ∈ dyadicSlices Aux,
      ∑ primeBlock ∈ dyadicSlices Prime, (1 + GammaCount.hbAbsoluteMass Prime primeBlock)) ≤
        N ^ (4 / (10 : ℝ) ^ 18) := by
    simp only [sum_add_distrib]
    apply (add_le_add hcount hHB').trans
    calc
      _ = 2 * N ^ (3 / (10 : ℝ) ^ 18) := by ring
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (3 / (10 : ℝ) ^ 18) :=
        mul_le_mul_of_nonneg_right (two_le_omega_power hN) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  apply (mul_le_mul (GammaCount.actual_family_l1_le hN) hmass
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun b _ =>
      add_nonneg zero_le_one (GammaCount.hbAbsoluteMass_nonneg _ b))))) (by positivity)).trans
  rw [← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN1
  norm_num

end
end Erdos287.ClassicalDI.Dispersion
