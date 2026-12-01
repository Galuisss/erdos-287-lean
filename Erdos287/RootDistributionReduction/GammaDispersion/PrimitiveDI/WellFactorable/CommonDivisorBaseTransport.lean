import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorBase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullData

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem PrimitiveBaseGates.equal_modulus_gate_dilate (b : PrimitiveBaseGates) (B d m n : ℕ)
    [NeZero B] (hL : b.leftModulus = B) (hR : b.rightModulus = B) (hd : d.Coprime B) :
    b.gate (d * m) (d * n) ↔ b.gate m n := by
  simp only [PrimitiveBaseGates.gate, hL, hR, Nat.gcd_self]
  exact sharedCommon_equal_modulus_gate B b.leftCoefficient b.rightCoefficient d m n hd

theorem reciprocalBaseCoordinate_val_dilate (B A c d m : ℕ) [NeZero B]
    (hd : d.Coprime B) (hm : m.Coprime B) :
    (((d : ℤ) * ((reciprocalBaseCoordinate B A c (d * m)).val : ℤ) : ℤ) : ZMod B) =
      (((reciprocalBaseCoordinate B A c m).val : ℤ) : ZMod B) := by
  simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using
    reciprocalBaseCoordinate_dilate_cancel B A c d m hd hm

theorem sharedWFFullExpression_base_congr (Δ q₁ q₂ r₁ r₂ s m n : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero m]
    (a b₁ b₂ base base' t h : ℤ) (hbase : (base : ZMod Δ) = (base' : ZMod Δ)) :
    sharedWFFullExpression Δ q₁ q₂ r₁ r₂ s m n a b₁ b₂ base t h =
      sharedWFFullExpression Δ q₁ q₂ r₁ r₂ s m n a b₁ b₂ base' t h := by
  simp only [sharedWFFullExpression, sharedWFRootCorrection, hbase]

end

end Erdos287.PairPrimeMoment
