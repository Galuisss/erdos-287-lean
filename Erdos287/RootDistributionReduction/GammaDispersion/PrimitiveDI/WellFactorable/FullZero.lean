import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullData

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sharedWFFullExpression_zero_of_not_coprime (Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero n₁]
    (a b₁ b₂ m₀ t h : ℤ) (hcop : ¬n₁.Coprime n₂) :
    sharedWFFullExpression Δ q₁ q₂ r₁ r₂ s n₁ n₂ a b₁ b₂ m₀ t h = 0 := by
  have hu : ¬IsUnit (((Δ * (q₁ * r₁) * n₂ : ℕ) : ZMod ((q₂ * r₂) * n₁))) := by
    intro hu
    have hh := (ZMod.isUnit_iff_coprime _ _).mp hu
    exact hcop (((hh.of_dvd_left (dvd_mul_left n₂ (Δ * (q₁ * r₁)))).of_dvd_right
      (dvd_mul_left n₁ (q₂ * r₂))).symm)
  simp only [sharedWFFullExpression, Kloosterman.reciprocalPhase, ite_eq_right hu, mul_zero, zero_mul]

end

end Erdos287.PairPrimeMoment
