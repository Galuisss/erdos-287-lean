import Erdos287.ClassicalDI.SharedShort.NativeScales.LabelBounds
import Erdos287.ClassicalDI.SharedShort.FixedGeometry

namespace Erdos287.ClassicalDI.SharedShort.NativeScales
noncomputable section
open Finset PairPrimeMoment Mobius.Transport
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}

 theorem profile_upper_cap_M0
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (a m S : ℕ) (hS : 0 < S) {M I : ℝ} (hM : 0 ≤ M) (hI : 0 < I) (hMI : M ≤ 2 * I)
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : labelSupport hN a m S l) (hz : labelSupport hN a m S z)
    (hg : (Native.actualSharedLabelOverlap l z : ℝ) ≤ x ^ IntervalMean.v)
    (c : ℕ) (hc : Nat.log 2 (Native.actualSharedLabelStaticPeriod l z 1) = c) :
    6 * M / ((2 : ℝ) ^ c * S) ≤ x ^ (20 * IntervalMean.v) * I /
      (nativeFixedModulus A e * ((2 : ℝ) ^ a) ^ 2 * ((2 : ℝ) ^ m / S) ^ 2 * S) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hF0 : (0 : ℝ) < Dispersion.zeroModeFixedModulus A (e (.inl 0)) := by
    exact_mod_cast Dispersion.zeroModeFixedModulus_pos A (e (.inl 0))
  have hAj : (0 : ℝ) < A.primeSlopes (e (.inl 1)) := by exact_mod_cast A.primeSlopes_pos _
  have hF : 0 < nativeFixedModulus A e := by
    unfold nativeFixedModulus
    exact_mod_cast Nat.mul_pos (A.primeSlopes_pos (e (.inl 1)))
      (Dispersion.zeroModeFixedModulus_pos A (e (.inl 0)))
  have hlog := (Nat.log_eq_iff (Or.inr ⟨(by norm_num : 1 < 2), (labelStaticPeriod_pos l z).ne'⟩)).mp hc
  have hC : (Native.actualSharedLabelStaticPeriod l z 1 : ℝ) ≤ 2 * (2 : ℝ) ^ c := by
    have hh : (Native.actualSharedLabelStaticPeriod l z 1 : ℝ) < (2 : ℝ) ^ (c + 1) := by exact_mod_cast hlog.2
    rw [pow_succ] at hh
    linarith
  have hlower := label_period_lower hN a m S hS l z hl hz hg
  have hperiod : (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * ((2 : ℝ) ^ a) ^ 2 *
      ((2 : ℝ) ^ m / S) ^ 2 ≤ 8 * x ^ IntervalMean.v * (2 : ℝ) ^ c := by
    have hh := mul_le_mul_of_nonneg_left hC (show 0 ≤ 4 * x ^ IntervalMean.v by positivity)
    nlinarith only [hlower, hh]
  have hAjF : (A.primeSlopes (e (.inl 1)) : ℝ) ≤ nativeFixedModulus A e := by
    unfold nativeFixedModulus
    exact_mod_cast Nat.le_mul_of_pos_right (A.primeSlopes (e (.inl 1)))
      (Dispersion.zeroModeFixedModulus_pos A (e (.inl 0)))
  have hAjX := hAjF.trans (nativeFixedModulus_M0 A e hD hx)
  have h96 : (96 : ℝ) ≤ x ^ IntervalMean.v := fixed_constant_M0 hx (by norm_num)
  have hcost : 96 * (A.primeSlopes (e (.inl 1)) : ℝ) * x ^ IntervalMean.v ≤ x ^ (20 * IntervalMean.v) := by
    calc
      _ ≤ x ^ IntervalMean.v * x ^ IntervalMean.v * x ^ IntervalMean.v := by gcongr
      _ = x ^ (3 * IntervalMean.v) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (x_one_le hx) (by norm_num [IntervalMean.v])
  apply (div_le_div_iff₀ (mul_pos (by positivity) hSR) (by positivity :
    0 < nativeFixedModulus A e * ((2 : ℝ) ^ a) ^ 2 * ((2 : ℝ) ^ m / S) ^ 2 * S)).mpr
  calc
    _ = (6 * M * (A.primeSlopes (e (.inl 1)) : ℝ)) *
        ((Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * ((2 : ℝ) ^ a) ^ 2 *
          ((2 : ℝ) ^ m / S) ^ 2) * S := by unfold nativeFixedModulus; push_cast; ring
    _ ≤ (6 * M * (A.primeSlopes (e (.inl 1)) : ℝ)) *
        (8 * x ^ IntervalMean.v * (2 : ℝ) ^ c) * S := by gcongr
    _ = (48 * (A.primeSlopes (e (.inl 1)) : ℝ) * x ^ IntervalMean.v * (2 : ℝ) ^ c) * M * S := by ring
    _ ≤ (48 * (A.primeSlopes (e (.inl 1)) : ℝ) * x ^ IntervalMean.v * (2 : ℝ) ^ c) * (2 * I) * S := by gcongr
    _ = (96 * (A.primeSlopes (e (.inl 1)) : ℝ) * x ^ IntervalMean.v) * (I * (2 : ℝ) ^ c * S) := by ring
    _ ≤ x ^ (20 * IntervalMean.v) * (I * (2 : ℝ) ^ c * S) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by ring

end
end Erdos287.ClassicalDI.SharedShort.NativeScales
