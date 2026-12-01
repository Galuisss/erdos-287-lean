import Erdos287.ClassicalDI.SieveModel.RhoFusion
import Erdos287.FactorableUpper.Convolution
import Erdos287.RootDistributionReduction.FusedStage

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve Erdos287.FactorableUpper Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def fusedSieveCarrier (N : ℝ) : Finset ℕ := Icc 1 ⌊N ^ (bs + 4 * δ ^ 2)⌋₊
def rhoSieveCarrier (N : ℝ) : Finset ℕ := Icc 1 ⌊N ^ (4 * δ ^ 2)⌋₊

theorem complexCoefficient_support_scale {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {q : ℕ}
    (hq : complexCoefficient A e N hN L R q ≠ 0) : (q : ℝ) ≤ N ^ bs := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  rw [complexCoefficient_apply] at hq
  have hs := twoStageCoefficient_support_scale (smallStageSieve A e N hN L R)
    (largeStagePrimes N) (fun _ hp => largeStagePrimes_prime hp) N (primeCutoff N)
    (largeSieveLevel N) (ClassicalDI.FactorableUpper.largeRosserLevel_bounds
      (Threshold.legacy_quarter_le hN)).1 (Complex.ofReal_ne_zero.mp hq)
  have hR : (Selberg.smallPrimeLevel N : ℝ) ^ 2 ≤ N ^ (1 / (10 : ℝ) ^ 8) := by
    exact_mod_cast Selberg.smallPrimeLevel_sq_le hN0
  calc
    _ ≤ (Selberg.smallPrimeLevel N : ℝ) ^ 2 * largeSieveLevel N := hs
    _ ≤ N ^ (1 / (10 : ℝ) ^ 8) * largeSieveLevel N :=
      mul_le_mul_of_nonneg_right hR (by unfold largeSieveLevel ClassicalDI.FactorableUpper.largeRosserLevel; positivity)
    _ = N ^ (1 / (10 : ℝ) ^ 8 + (bs - 1 / (10 : ℝ) ^ 7)) := by
      unfold largeSieveLevel ClassicalDI.FactorableUpper.largeRosserLevel
      exact (Real.rpow_add hN0 _ _).symm
    _ ≤ N ^ bs := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)

theorem actualRhoCoefficient_mem_carrier (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d : ℕ} (hd : actualRhoCoefficient A N d ≠ 0) :
    d ∈ rhoSieveCarrier N := by
  have hs := ClassicalDI.FactorableUpper.rhoExpandedCoefficient_support _ _ (by norm_num [δ])
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hd
  exact mem_Icc.mpr ⟨hs.1, Nat.le_floor hs.2.1⟩

theorem actualRhoTwoStageCoefficient_mem_carrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {q : ℕ}
    (hq : actualRhoTwoStageCoefficient A e N hN L R q ≠ 0) : q ∈ fusedSieveCarrier N := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hq0 : q ≠ 0 := by intro hz; subst q; exact hq ArithmeticFunction.map_zero
  have hb := convolution_support (complexCoefficient A e N hN L R) (actualRhoCoefficient A N)
    (Real.rpow_nonneg hN0.le bs) (fun d hd => complexCoefficient_support_scale A e N hN L R hd)
    (fun d hd => (ClassicalDI.FactorableUpper.rhoExpandedCoefficient_support _ _ (by norm_num [δ])
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hd).2.1) hq
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hq0, Nat.le_floor (by
    simpa only [← Real.rpow_add hN0] using hb)⟩

theorem actualRhoTwoStageCoefficient_carrier_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (∑ q ∈ m.divisors, actualRhoTwoStageCoefficient A e N hN L R q) =
      ∑ q ∈ fusedSieveCarrier N, if q ∣ m then actualRhoTwoStageCoefficient A e N hN L R q else 0 :=
  complex_sum_divisors_eq_carrier _ _
    (fun q hq => actualRhoTwoStageCoefficient_mem_carrier A e N hN L R hq) hm

end
end Erdos287.ClassicalDI.SieveModel
