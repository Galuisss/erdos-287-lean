import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationCRT

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local instance] lcmNeZero

def dilatedCRTAddChar (a q₁ q₂ c₁ c₂ m n : ℕ) [NeZero a] [NeZero q₁] [NeZero q₂]
    (hc : longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]) (h : ℤ) : ℂ :=
  ZMod.stdAddChar ((h : ZMod (a * Nat.lcm q₁ q₂)) *
    ((a * mergedRootResidue q₁ q₂ (longInverseResidue q₁ c₁ m)
      (longInverseResidue q₂ c₂ n) hc : ℕ) : ZMod (a * Nat.lcm q₁ q₂)))

theorem pairedCRTPhase_eq_dilatedChar (a q₁ q₂ c₁ c₂ m n : ℕ) [NeZero a] [NeZero q₁] [NeZero q₂]
    (hm : m.Coprime q₁) (hn : n.Coprime q₂)
    (hc : longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]) (h : ℤ) :
    pairedCRTPhase q₁ q₂ c₁ c₂ m n h = dilatedCRTAddChar a q₁ q₂ c₁ c₂ m n hc h :=
  pairedCRTPhase_dilate a q₁ q₂ c₁ c₂ m n hm hn hc h

end

end Erdos287.PairPrimeMoment
