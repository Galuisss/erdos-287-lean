import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Active
import Erdos287.ClassicalDI.Dispersion.TemplateScale

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualPairCarrierRootWeight_modulus_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ) ∧ (p.2 : ℝ) ≤ N ^ (2 * δ))
    (f : ArithmeticFunction ℂ) {Aux WF : Finset ℕ} {s : ℕ}
    (i : Dispersion.ActualDensityRoot A e N Aux WF s)
    (hi : actualPairCarrierRootWeight P hN f i ≠ 0) :
    (Dispersion.actualDensityModulus i : ℝ) ≤ N ^ (11 / 20 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hp := hP _ (actualPairCarrierRootWeight_mem P hN f i hi)
  have haux := hp.2
  have hq := hp.1
  have hfixed := Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 0))
  calc
    _ = ((A.primeSlopes (e (.inl 0)) : ℝ) * SieveModel.modulus A) * i.1.val.1 * (i.1.val.2 * s : ℕ) := by
      simp only [Dispersion.actualDensityModulus, Nat.cast_mul]
      ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 * δ) * N ^ (27 / 50 : ℝ) := by gcongr
    _ = N ^ (1 / (10 : ℝ) ^ 18 + 2 * δ + 27 / 50) := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ])

theorem actualPairCarrierRootWeight_lcm_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ) ∧ (p.2 : ℝ) ≤ N ^ (2 * δ))
    (f : ArithmeticFunction ℂ) {Aux WF : Finset ℕ} {s : ℕ}
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s)
    (hi : actualPairCarrierRootWeight P hN f i ≠ 0) (hz : actualPairCarrierRootWeight P hN f z ≠ 0) :
    (Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℝ) ≤ N ^ (11 / 10 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  calc
    _ ≤ (Dispersion.actualDensityModulus i : ℝ) * Dispersion.actualDensityModulus z := by
      exact_mod_cast Nat.lcm_le_mul (NeZero.pos (Dispersion.actualDensityModulus i))
        (NeZero.pos (Dispersion.actualDensityModulus z))
    _ ≤ N ^ (11 / 20 : ℝ) * N ^ (11 / 20 : ℝ) := by
      exact mul_le_mul (actualPairCarrierRootWeight_modulus_bound_M0 A e hD hN P hP f i hi)
        (actualPairCarrierRootWeight_modulus_bound_M0 A e hD hN P hP f z hz) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add (Threshold.pos_of_quarter_le hN)]; norm_num

def lcmDyadicIndex (N : ℝ) : ℕ := Nat.log 2 ⌈N ^ (3 / 2 : ℝ)⌉₊ + 1

theorem lcmDyadicIndex_bounds_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    N ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ lcmDyadicIndex N ∧
      (2 : ℝ) ^ lcmDyadicIndex N ≤ 4 * N ^ (3 / 2 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  let Z := ⌈N ^ (3 / 2 : ℝ)⌉₊
  have hZ0 : 0 < Z := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN0 _)
  have hbelow : (2 : ℕ) ^ (Nat.log 2 Z) ≤ Z := Nat.pow_log_le_self 2 hZ0.ne'
  have habove : Z < 2 ^ (Nat.log 2 Z + 1) := Nat.lt_pow_succ_log_self (by decide) Z
  have hp1 : 1 ≤ N ^ (3 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hZ : (Z : ℝ) ≤ 2 * N ^ (3 / 2 : ℝ) :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le _)).le.trans (by linarith only [hp1])
  constructor
  · exact (Nat.le_ceil _).trans (by exact_mod_cast habove.le)
  · have hpow : (2 : ℝ) ^ lcmDyadicIndex N ≤ 2 * (Z : ℝ) := by
      unfold lcmDyadicIndex
      rw [pow_succ]
      have hh : (2 : ℝ) ^ Nat.log 2 Z ≤ Z := by exact_mod_cast hbelow
      dsimp only [Z] at hh
      nlinarith only [hh]
    exact hpow.trans (by linarith only [hZ])

theorem actualPairCarrierRootWeight_lcm_dyadic_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ) ∧ (p.2 : ℝ) ≤ N ^ (2 * δ))
    (f : ArithmeticFunction ℂ) {Aux WF : Finset ℕ} {s : ℕ}
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s)
    (hi : actualPairCarrierRootWeight P hN f i ≠ 0) (hz : actualPairCarrierRootWeight P hN f z ≠ 0) :
    Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ lcmDyadicIndex N := by
  have hh := actualPairCarrierRootWeight_lcm_bound_M0 A e hD hN P hP f i z hi hz
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hp := hh.trans ((Real.rpow_le_rpow_of_exponent_le hN1
    (by norm_num : (11 / 10 : ℝ) ≤ 3 / 2)).trans (lcmDyadicIndex_bounds_M0 hN).1)
  exact_mod_cast hp

end
end Erdos287.ClassicalDI.SharedShort.HB
