import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LcmEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

theorem actualSharedClassPeriod_aux_lcm_dvd (i z : ActualDensityRoot A e N S T 1) :
    Nat.lcm i.1.val.1 z.1.val.1 ∣ actualSharedClassPeriod i z := by
  have hz := actualSharedClassPeriod_aux_left_dvd z i
  rw [actualSharedClassPeriod_symm z i] at hz
  exact Nat.lcm_dvd (actualSharedClassPeriod_aux_left_dvd i z) hz

theorem actualSharedClassPeriod_overlap_lower (i z : ActualDensityRoot A e N S T 1)
    (Q : ℕ) (hQi : Q ≤ i.1.val.1) (hQz : Q ≤ z.1.val.1) (G : ℝ)
    (hg : (Nat.gcd i.1.val.1 z.1.val.1 : ℝ) ≤ G) :
    (Q : ℝ) ^ 2 ≤ G * (actualSharedClassPeriod i z : ℝ) :=
  sharedShort_lcm_modulus_lower i.1.val.1 z.1.val.1 (actualSharedClassPeriod i z) Q G
    (Nat.pos_of_ne_zero (actualDensityLabel_good i.1).1.ne_zero)
    (Nat.pos_of_ne_zero (actualDensityLabel_good z.1).1.ne_zero) hQi hQz
    (actualSharedClassPeriod_aux_lcm_dvd i z) (actualSharedClassPeriod_pos i z) hg

end

end Erdos287.PairPrimeMoment
