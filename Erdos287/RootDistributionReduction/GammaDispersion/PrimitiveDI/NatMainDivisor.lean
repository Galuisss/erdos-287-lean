import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.BaseFactors

namespace Erdos287.PairPrimeMoment

def crossAuxMainDivisor (q r a : ℕ) : ℕ := Nat.gcd q r * crossAuxDivisor q r a

theorem crossAuxMainDivisor_dvd (q r a : ℕ) : crossAuxMainDivisor q r a ∣ q := by
  have he : Nat.gcd q r * mainPrimitive q r = q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)
  have hd := Nat.mul_dvd_mul_left (Nat.gcd q r) (Nat.gcd_dvd_left (mainPrimitive q r) a)
  rw [he] at hd
  exact hd

theorem crossAuxMainDivisor_pos (q r a : ℕ) (hq : 0 < q) : 0 < crossAuxMainDivisor q r a := by
  have hu : 0 < mainPrimitive q r :=
    Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q r)) (Nat.gcd_pos_of_pos_left r hq)
  exact Nat.mul_pos (Nat.gcd_pos_of_pos_left r hq) (Nat.gcd_pos_of_pos_left a hu)

theorem crossAuxBaseLeft_eq_fixed_aux_main (F q r a b : ℕ) :
    crossAuxBaseLeft F q r a b = F * a * crossAuxMainDivisor q r b := by
  unfold crossAuxBaseLeft crossAuxMainDivisor
  ring

theorem crossAuxBaseRight_eq_fixed_aux_main (F q r a b : ℕ) :
    crossAuxBaseRight F q r a b = F * b * crossAuxMainDivisor r q a := by
  unfold crossAuxBaseRight crossAuxMainDivisor
  rw [Nat.gcd_comm r q]
  ring

end Erdos287.PairPrimeMoment
