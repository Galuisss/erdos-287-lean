import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveCRT.NatPeriod

namespace Erdos287.PairPrimeMoment

def crossAuxBaseLeft (F q r a b : ℕ) : ℕ := F * Nat.gcd q r * (a * crossAuxDivisor q r b)

def crossAuxBaseRight (F q r a b : ℕ) : ℕ := F * Nat.gcd q r * (b * crossAuxDivisor r q a)

theorem crossAuxDivisor_mul_aux_dvd_lcm {q r a b : ℕ} (hqa : q.Coprime a) :
    a * crossAuxDivisor q r b ∣ Nat.lcm a b := by
  have hda : (crossAuxDivisor q r b).Coprime a :=
    (hqa.of_dvd_left (mainPrimitive_dvd q r)).of_dvd_left (Nat.gcd_dvd_left (mainPrimitive q r) b)
  exact hda.symm.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left a b)
    ((crossAuxDivisor_dvd_aux q r b).trans (Nat.dvd_lcm_right a b))

theorem crossAuxBaseLeft_dvd_base {F q r a b : ℕ} (hqa : q.Coprime a) :
    crossAuxBaseLeft F q r a b ∣ F * Nat.gcd q r * Nat.lcm a b :=
  Nat.mul_dvd_mul_left (F * Nat.gcd q r) (crossAuxDivisor_mul_aux_dvd_lcm hqa)

theorem crossAuxBaseRight_dvd_base {F q r a b : ℕ} (hrb : r.Coprime b) :
    crossAuxBaseRight F q r a b ∣ F * Nat.gcd q r * Nat.lcm a b := by
  exact Nat.mul_dvd_mul_left (F * Nat.gcd q r) (by
    simpa only [Nat.lcm_comm a b] using crossAuxDivisor_mul_aux_dvd_lcm (q := r) (r := q) hrb)

theorem canonical_modulus_eq_base_primitive (F q r a b : ℕ) :
    F * a * q = crossAuxBaseLeft F q r a b * crossAuxPrimitive q r b := by
  have hq : q = Nat.gcd q r * mainPrimitive q r :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
  calc
    _ = F * a * (Nat.gcd q r * (crossAuxDivisor q r b * crossAuxPrimitive q r b)) := by
      conv_lhs => rw [hq]
      rw [mainPrimitive_eq_crossAux q r b]
    _ = _ := by unfold crossAuxBaseLeft; ring

theorem canonical_modulus_eq_base_primitive_right (F q r a b : ℕ) :
    F * b * r = crossAuxBaseRight F q r a b * crossAuxPrimitive r q a := by
  simpa only [crossAuxBaseLeft, crossAuxBaseRight, Nat.gcd_comm r q] using
    canonical_modulus_eq_base_primitive F r q b a

theorem crossAuxBase_lcm {F q r a b : ℕ} (hqa : q.Coprime a) (hrb : r.Coprime b) :
    Nat.lcm (crossAuxBaseLeft F q r a b) (crossAuxBaseRight F q r a b) =
      F * Nat.gcd q r * Nat.lcm a b := by
  unfold crossAuxBaseLeft crossAuxBaseRight
  rw [Nat.lcm_mul_left]
  congr 1
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (crossAuxDivisor_mul_aux_dvd_lcm hqa)
      (by simpa only [Nat.lcm_comm a b] using crossAuxDivisor_mul_aux_dvd_lcm (q := r) (r := q) hrb)
  · exact Nat.lcm_dvd
      ((dvd_mul_right a (crossAuxDivisor q r b)).trans (Nat.dvd_lcm_left _ _))
      ((dvd_mul_right b (crossAuxDivisor r q a)).trans (Nat.dvd_lcm_right _ _))

theorem gcd_base_primitive_moduli (D₁ D₂ U V : ℕ)
    (hU : U.Coprime (D₂ * V)) (hV : V.Coprime (D₁ * U)) :
    Nat.gcd (D₁ * U) (D₂ * V) = Nat.gcd D₁ D₂ := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact (hU.of_dvd_right (Nat.gcd_dvd_right (D₁ * U) (D₂ * V))).symm.dvd_of_dvd_mul_right
        (Nat.gcd_dvd_left (D₁ * U) (D₂ * V))
    · exact (hV.of_dvd_right (Nat.gcd_dvd_left (D₁ * U) (D₂ * V))).symm.dvd_of_dvd_mul_right
        (Nat.gcd_dvd_right (D₁ * U) (D₂ * V))
  · exact Nat.dvd_gcd
      ((Nat.gcd_dvd_left D₁ D₂).trans (dvd_mul_right D₁ U))
      ((Nat.gcd_dvd_right D₁ D₂).trans (dvd_mul_right D₂ V))

end Erdos287.PairPrimeMoment
