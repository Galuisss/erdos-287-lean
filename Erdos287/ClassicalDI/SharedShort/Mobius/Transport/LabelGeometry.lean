import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.LabelSupport
import Erdos287.ClassicalDI.SharedShort.Native.LabelArithmeticInequalities
import Erdos287.RootDistributionReduction.ModerateTypeI.DyadicGeometry

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem labelSupport_aux_interval
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (l : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : labelSupport hN auxBlock mainBlock S l) :
    l.val.1 ∈ Ico (2 ^ auxBlock) (2 * 2 ^ auxBlock) := by
  have hpos := Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good l).1.ne_zero
  have hh := dyadicSlice_positive_bounds _ hl.1 hpos
  exact mem_Ico.mpr ⟨hh.1, by simpa only [pow_succ, mul_comm] using hh.2⟩

theorem labelSupport_main_window
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ) (hS : 0 < S)
    (l : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : labelSupport hN auxBlock mainBlock S l) :
    ((2 : ℝ) ^ mainBlock / S) / 2 ≤ l.val.2 ∧
      (l.val.2 : ℝ) ≤ 2 * ((2 : ℝ) ^ mainBlock / S) := by
  have hlo : (2 : ℝ) ^ mainBlock ≤ (l.val.2 : ℝ) * (2 * S) := by exact_mod_cast hl.2.1
  have hhi : (l.val.2 : ℝ) * S < (2 : ℝ) ^ (mainBlock + 1) := by exact_mod_cast hl.2.2
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  constructor
  · rw [div_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (S : ℝ) * 2)).mpr
    nlinarith only [hlo]
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hSR).mpr
    rw [pow_succ] at hhi
    linarith

/-- Positive static label periods are determined by the original aux/r coordinates. -/
theorem labelStaticPeriod_pos (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) :
    0 < Native.actualSharedLabelStaticPeriod l z 1 := by
  have hl : 0 < l.val.1 * l.val.2 := Nat.mul_pos
    (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good l).1.ne_zero)
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good l).2.2.2.1)
  have hz : 0 < z.val.1 * z.val.2 := Nat.mul_pos
    (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good z).1.ne_zero)
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good z).2.2.2.1)
  unfold Native.actualSharedLabelStaticPeriod Native.actualSharedLabelOverlap
  apply Nat.mul_pos _ (by decide : 0 < (1 : ℕ))
  apply Nat.mul_pos
  · apply Nat.mul_pos
    · exact Nat.mul_pos (Dispersion.zeroModeFixedModulus_pos A (e (.inl 0))) (Nat.gcd_pos_of_pos_left _ hl)
    · exact Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hl)
  · exact Nat.div_pos (Nat.le_of_dvd hz (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hz)

/-- The original static period is Ai₀W times the lcm of the two aux/r products. -/
theorem labelStaticPeriod_eq_lcm (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) :
    Native.actualSharedLabelStaticPeriod l z 1 =
      Dispersion.zeroModeFixedModulus A (e (.inl 0)) *
        Nat.lcm (l.val.1 * l.val.2) (z.val.1 * z.val.2) := by
  have hl : 0 < l.val.1 * l.val.2 := Nat.mul_pos
    (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good l).1.ne_zero)
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good l).2.2.2.1)
  have hz : 0 < z.val.1 * z.val.2 := Nat.mul_pos
    (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good z).1.ne_zero)
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good z).2.2.2.1)
  let a := l.val.1 * l.val.2
  let b := z.val.1 * z.val.2
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ hl
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left _ _
  have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right _ _
  have hmul : Nat.gcd a b * ((a / Nat.gcd a b) * (b / Nat.gcd a b)) = Nat.lcm a b := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = (Nat.gcd a b * (a / Nat.gcd a b)) * (Nat.gcd a b * (b / Nat.gcd a b)) := by ring
      _ = a * b := by rw [Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
      _ = _ := (Nat.gcd_mul_lcm a b).symm
  unfold Native.actualSharedLabelStaticPeriod Native.actualSharedLabelOverlap
  rw [Nat.gcd_comm (z.val.1 * z.val.2) (l.val.1 * l.val.2), mul_one]
  change _ = _
  calc
    _ = Dispersion.zeroModeFixedModulus A (e (.inl 0)) *
        (Nat.gcd a b * ((a / Nat.gcd a b) * (b / Nat.gcd a b))) := by dsimp [a, b]; ring
    _ = _ := by rw [hmul]

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
