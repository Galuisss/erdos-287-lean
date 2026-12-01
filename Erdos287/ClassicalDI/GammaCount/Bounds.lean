import Erdos287.ClassicalDI.GammaCount.Finite
import Erdos287.ClassicalDI.Dispersion.GammaGeometry
import Erdos287.ClassicalDI.FactorableUpper.Family

namespace Erdos287.ClassicalDI.GammaCount

noncomputable section

open Finset Erdos287.FactorableUpper Erdos287.PairPrimeMoment
open scoped Classical

set_option linter.constructorNameAsVariable false

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  rosserFamilyCoefficient codeModulus dyadicCount

/-- The complete original Rosser family at the new classical sieve level. -/
theorem actual_family_l1_polylog {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)] :
    (∑ u : RosserFourierIndex N,
      ‖rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N) u‖) ≤
        (100 * Real.log N) ^ (4 * 10 ^ 18) := by
  have hlevel : 1 < SieveModel.largeSieveLevel N ∧ SieveModel.largeSieveLevel N ≤ N :=
    ClassicalDI.FactorableUpper.largeRosserLevel_bounds (Threshold.legacy_quarter_le hN)
  have hh := rosserFamilyCoefficient_l1_M26 (N := N) (D := SieveModel.largeSieveLevel N)
    (Threshold.legacy_quarter_le hN) hlevel.1 hlevel.2
  with_reducible
    convert hh using 1
    apply Finset.sum_congr
    · ext u
      simp only [Finset.mem_univ]
    · intro u hu
      rfl

theorem actual_family_l1_le {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)] :
    (∑ u : RosserFourierIndex N,
      ‖rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N) u‖) ≤
        N ^ (1 / (10 : ℝ) ^ 18) :=
  (actual_family_l1_polylog hN).trans
    (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN)
      (by norm_num : (4 * 10 ^ 18 : ℕ) ≤ 10 ^ 20))

theorem actual_gamma_dyadic_hb_mass_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ)
    (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R) :
    (∑ _mainBlock ∈ dyadicSlices (Dispersion.largeGammaCarrier N),
      ∑ _auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support),
      ∑ primeBlock ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
        hbAbsoluteMass (Ioc (A.primeForm (e (.inl 0)) L) t) primeBlock) ≤
          N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  have hp (r : ℝ) (hr : r ≤ 10) : N ^ r ≤ N ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast N 10]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le hr
  apply dyadic_hb_triple_mass_le (Threshold.legacy_quarter_le hN)
  · intro q hq
    exact (Dispersion.largeGammaCarrier_bounds hN0 hq).2.trans
      (hp _ (by norm_num [bs, δ]))
  · intro aux haux
    exact (Dispersion.retainedLabelCarrier_actual_bounds e hN1 haux).2.trans
      (hp _ (by norm_num [δ]))
  · intro m hm
    have hmR : (m : ℝ) ≤ A.primeForm (e (.inl 0)) R := by
      exact_mod_cast (mem_Ioc.mp hm).2.trans htt
    exact hmR.trans ((Dispersion.primeForm_endpoint_bounds A hD hN _ hRN).trans
      (hp _ (by norm_num)))

/-- The exact finite coefficient mass of the actual Γ dyadic/HB expansion. -/
theorem actual_gamma_index_mass_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)] (L R t : ℕ)
    (_hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N)
    (htt : t ≤ A.primeForm (e (.inl 0)) R) :
    (∑ u : RosserFourierIndex N,
      ‖rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N) u‖) *
    (∑ _mainBlock ∈ dyadicSlices (Dispersion.largeGammaCarrier N),
      ∑ _auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support),
      ∑ primeBlock ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
        (4 * ((activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) primeBlock 1).card : ℝ) +
         6 * ((activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) primeBlock 2).card : ℝ) +
         4 * ((activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) primeBlock 3).card : ℝ) +
         ((activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) primeBlock 4).card : ℝ))) ≤
      N ^ (2 / (10 : ℝ) ^ 18) := by
  have hc := actual_gamma_dyadic_hb_mass_le A e hD hN L R t hRN htt
  have htotal := mul_le_mul (actual_family_l1_le hN) hc
    (by exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg
      (fun block _ => hbAbsoluteMass_nonneg _ block))))
    (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _)
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := htotal
    _ = _ := by rw [← Real.rpow_add (Threshold.pos_of_quarter_le hN)]; congr 1; ring

end
end Erdos287.ClassicalDI.GammaCount
