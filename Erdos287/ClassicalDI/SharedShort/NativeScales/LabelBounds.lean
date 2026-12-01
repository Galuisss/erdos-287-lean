import Erdos287.ClassicalDI.SharedShort.NativeScales.FiniteCounts
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.LabelGeometry
import Erdos287.RootDistributionReduction.ModerateTypeI.DyadicGeometry

namespace Erdos287.ClassicalDI.SharedShort.NativeScales
noncomputable section
open Finset PairPrimeMoment Mobius.Transport
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

 theorem label_aux_window (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (a m S : ℕ) (l : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : labelSupport hN a m S l) :
    2 ^ a ≤ l.val.1 ∧ l.val.1 < 2 * 2 ^ a := by
  have hh := dyadicSlice_positive_bounds _ hl.1
    (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good l).1.ne_zero)
  simpa only [pow_succ, mul_comm] using hh

 theorem label_product_window (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (a m S : ℕ) (hS : 0 < S) (l : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : labelSupport hN a m S l) :
    (2 : ℝ) ^ a * ((2 : ℝ) ^ m / S) / 2 ≤ (l.val.1 * l.val.2 : ℕ) ∧
      (l.val.1 * l.val.2 : ℕ) ≤ 4 * (2 : ℝ) ^ a * ((2 : ℝ) ^ m / S) := by
  have ha := label_aux_window hN a m S l hl
  have hr := labelSupport_main_window hN a m S hS l hl
  have hlo : (2 : ℝ) ^ a ≤ l.val.1 := by exact_mod_cast ha.1
  have hhi : (l.val.1 : ℝ) ≤ 2 * (2 : ℝ) ^ a := by exact_mod_cast ha.2.le
  have hR : 0 ≤ (2 : ℝ) ^ m / S := by positivity
  constructor
  · have hh := mul_le_mul hlo hr.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m / S / 2)
      (Nat.cast_nonneg l.val.1)
    push_cast
    nlinarith only [hh]
  · have hh := mul_le_mul hhi hr.2 (Nat.cast_nonneg l.val.2) (by positivity)
    push_cast
    nlinarith only [hh]

 theorem label_period_product (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) :
    (Native.actualSharedLabelOverlap l z : ℝ) * Native.actualSharedLabelStaticPeriod l z 1 =
      (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) *
        (l.val.1 * l.val.2 : ℕ) * (z.val.1 * z.val.2 : ℕ) := by
  have he : Native.actualSharedLabelOverlap l z * Native.actualSharedLabelStaticPeriod l z 1 =
      Dispersion.zeroModeFixedModulus A (e (.inl 0)) * (l.val.1 * l.val.2) * (z.val.1 * z.val.2) := by
    rw [labelStaticPeriod_eq_lcm]
    unfold Native.actualSharedLabelOverlap
    calc
      _ = Dispersion.zeroModeFixedModulus A (e (.inl 0)) *
          (Nat.gcd (l.val.1 * l.val.2) (z.val.1 * z.val.2) *
            Nat.lcm (l.val.1 * l.val.2) (z.val.1 * z.val.2)) := by ring
      _ = _ := by rw [Nat.gcd_mul_lcm]; ring
  exact_mod_cast he

 theorem label_period_lower (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (a m S : ℕ) (hS : 0 < S) (l z : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : labelSupport hN a m S l) (hz : labelSupport hN a m S z)
    {G : ℝ} (hg : (Native.actualSharedLabelOverlap l z : ℝ) ≤ G) :
    (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * ((2 : ℝ) ^ a) ^ 2 *
        ((2 : ℝ) ^ m / S) ^ 2 ≤ 4 * G * Native.actualSharedLabelStaticPeriod l z 1 := by
  have hp := mul_le_mul (label_product_window hN a m S hS l hl).1
    (label_product_window hN a m S hS z hz).1 (by positivity) (by positivity)
  have hF := mul_le_mul_of_nonneg_left hp
    (Nat.cast_nonneg (Dispersion.zeroModeFixedModulus A (e (.inl 0))))
  have he := label_period_product l z
  have hgp := mul_le_mul_of_nonneg_right hg
    (Nat.cast_nonneg (Native.actualSharedLabelStaticPeriod l z 1))
  nlinarith only [hF, he, hgp]

 theorem label_period_upper (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (a m S : ℕ) (hS : 0 < S) (l z : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : labelSupport hN a m S l) (hz : labelSupport hN a m S z) :
    (Native.actualSharedLabelStaticPeriod l z 1 : ℝ) ≤
      16 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) *
        ((2 : ℝ) ^ a) ^ 2 * ((2 : ℝ) ^ m / S) ^ 2 := by
  have hll : 0 < l.val.1 * l.val.2 := Nat.mul_pos
    (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good l).1.ne_zero)
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good l).2.2.2.1)
  have hzz : 0 < z.val.1 * z.val.2 := Nat.mul_pos
    (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good z).1.ne_zero)
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good z).2.2.2.1)
  have hc : (Native.actualSharedLabelStaticPeriod l z 1 : ℝ) ≤
      (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) *
        (l.val.1 * l.val.2 : ℕ) * (z.val.1 * z.val.2 : ℕ) := by
    rw [labelStaticPeriod_eq_lcm]
    have hh := Nat.mul_le_mul_left (Dispersion.zeroModeFixedModulus A (e (.inl 0)))
      (Nat.lcm_le_mul hll hzz)
    have hh' : Dispersion.zeroModeFixedModulus A (e (.inl 0)) *
        Nat.lcm (l.val.1 * l.val.2) (z.val.1 * z.val.2) ≤
        Dispersion.zeroModeFixedModulus A (e (.inl 0)) * (l.val.1 * l.val.2) * (z.val.1 * z.val.2) := by
      simpa only [mul_assoc] using hh
    exact_mod_cast hh'
  have hp := mul_le_mul (label_product_window hN a m S hS l hl).2
    (label_product_window hN a m S hS z hz).2 (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hp
    (Nat.cast_nonneg (Dispersion.zeroModeFixedModulus A (e (.inl 0))))
  nlinarith only [hc, hh]

 theorem expanded_period_upper (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (a m S : ℕ) (l z : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : labelSupport hN a m S l) (hz : labelSupport hN a m S z)
    (d dL dR : ℕ) (hsplit : dL * dR = d) :
    (Native.actualSharedLabelExpandedClassPeriod l z dL dR : ℝ) ≤
      4 * ((A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℕ) : ℝ) *
        Native.actualSharedLabelOverlap l z * d * ((2 : ℝ) ^ a) ^ 2 := by
  have hnat : Native.actualSharedLabelExpandedClassPeriod l z dL dR ≤
      (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0))) *
        Native.actualSharedLabelOverlap l z * (l.val.1 * z.val.1) * d := by
    calc
      _ ≤ (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0))) *
          Native.actualSharedLabelOverlap l z * (l.val.1 * dR) * (z.val.1 * dL) := by
        unfold Native.actualSharedLabelExpandedClassPeriod Native.actualSharedLabelFixedModulus
          Native.actualSharedLabelAuxPrimitive
        gcongr <;> exact Nat.div_le_self _ _
      _ = _ := by rw [← hsplit]; ring
  have hreal : (Native.actualSharedLabelExpandedClassPeriod l z dL dR : ℝ) ≤
      ((A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℕ) : ℝ) *
        Native.actualSharedLabelOverlap l z * ((l.val.1 : ℝ) * z.val.1) * d := by
    exact_mod_cast hnat
  have ha : (l.val.1 : ℝ) ≤ 2 * (2 : ℝ) ^ a := by
    exact_mod_cast (label_aux_window hN a m S l hl).2.le
  have hb : (z.val.1 : ℝ) ≤ 2 * (2 : ℝ) ^ a := by
    exact_mod_cast (label_aux_window hN a m S z hz).2.le
  have hp : (l.val.1 : ℝ) * z.val.1 ≤ 4 * ((2 : ℝ) ^ a) ^ 2 := by
    have hh := mul_le_mul ha hb (Nat.cast_nonneg z.val.1) (by positivity)
    nlinarith only [hh]
  have hh := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ ((A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℕ) : ℝ) *
      Native.actualSharedLabelOverlap l z * d by positivity)
  nlinarith only [hreal, hh]

end
end Erdos287.ClassicalDI.SharedShort.NativeScales
