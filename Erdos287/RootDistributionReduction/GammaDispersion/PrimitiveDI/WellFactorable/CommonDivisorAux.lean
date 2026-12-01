import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorSplit

namespace Erdos287.PairPrimeMoment

theorem sharedAuxExpansion_gcd (q₁ q₂ dL dR : ℕ)
    (hRq : dR.Coprime q₂) (hLq : dL.Coprime q₁) (hRL : dR.Coprime dL) :
    Nat.gcd (q₁ * dR) (q₂ * dL) = Nat.gcd q₁ q₂ := by
  rw [(hRq.mul_right hRL).gcd_mul_right_cancel q₁, hLq.gcd_mul_right_cancel_right q₂]

theorem sharedAuxExpansion_lcm (q₁ q₂ dL dR : ℕ)
    (hRq : dR.Coprime q₂) (hLq : dL.Coprime q₁) (hRL : dR.Coprime dL) :
    Nat.lcm (q₁ * dR) (q₂ * dL) = (dL * dR) * Nat.lcm q₁ q₂ := by
  rw [Nat.lcm_eq_mul_div, sharedAuxExpansion_gcd q₁ q₂ dL dR hRq hLq hRL]
  have hp : q₁ * dR * (q₂ * dL) = (dL * dR) * (q₁ * q₂) := by ring
  rw [hp, Nat.mul_div_assoc _ ((Nat.gcd_dvd_left q₁ q₂).trans (dvd_mul_right q₁ q₂)),
    ← Nat.lcm_eq_mul_div]

theorem sharedCommonAux_gcd (q₁ q₂ d m : ℕ) (hd : d ≠ 0) (hdq : d.Coprime (q₁ * q₂)) :
    Nat.gcd (q₁ * sharedCommonRight d m) (q₂ * sharedCommonLeft d m) = Nat.gcd q₁ q₂ := by
  exact sharedAuxExpansion_gcd q₁ q₂ (sharedCommonLeft d m) (sharedCommonRight d m)
    ((hdq.of_dvd_left (sharedCommonRight_dvd d m hd)).of_dvd_right (dvd_mul_left q₂ q₁))
    ((hdq.of_dvd_left (sharedCommonLeft_dvd d m hd)).of_dvd_right (dvd_mul_right q₁ q₂))
    (sharedCommonLeft_coprime_right d m).symm

theorem sharedCommonAux_lcm (q₁ q₂ d m : ℕ) (hd : d ≠ 0) (hdq : d.Coprime (q₁ * q₂)) :
    Nat.lcm (q₁ * sharedCommonRight d m) (q₂ * sharedCommonLeft d m) = d * Nat.lcm q₁ q₂ := by
  rw [sharedAuxExpansion_lcm q₁ q₂ (sharedCommonLeft d m) (sharedCommonRight d m)
    ((hdq.of_dvd_left (sharedCommonRight_dvd d m hd)).of_dvd_right (dvd_mul_left q₂ q₁))
    ((hdq.of_dvd_left (sharedCommonLeft_dvd d m hd)).of_dvd_right (dvd_mul_right q₁ q₂))
    (sharedCommonLeft_coprime_right d m).symm, sharedCommonLeft_mul_right d m hd]

end Erdos287.PairPrimeMoment
