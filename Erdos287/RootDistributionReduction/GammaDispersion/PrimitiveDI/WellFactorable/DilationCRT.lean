import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.Dilation
import Erdos287.RootDistributionReduction.GammaDispersion.SquarePhase

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local instance] lcmNeZero

theorem pairedCRTPhase_dilate (a q₁ q₂ c₁ c₂ m n : ℕ)
    [NeZero a] [NeZero q₁] [NeZero q₂]
    (hm : m.Coprime q₁) (hn : n.Coprime q₂)
    (hc : longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]) (h : ℤ) :
    pairedCRTPhase q₁ q₂ c₁ c₂ m n h =
      ZMod.stdAddChar ((h : ZMod (a * Nat.lcm q₁ q₂)) *
        ((a * mergedRootResidue q₁ q₂ (longInverseResidue q₁ c₁ m)
          (longInverseResidue q₂ c₂ n) hc : ℕ) : ZMod (a * Nat.lcm q₁ q₂))) := by
  classical
  rw [pairedCRTPhase, ite_eq_left (And.intro hm hn), dite_eq_left hc]
  exact (stdAddChar_dilate_root a (Nat.lcm q₁ q₂) h _).symm

end

end Erdos287.PairPrimeMoment
