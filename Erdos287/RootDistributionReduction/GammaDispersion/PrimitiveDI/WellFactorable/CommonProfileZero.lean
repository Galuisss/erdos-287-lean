import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonFullProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical SchwartzMap FourierTransform

theorem sharedShort_reciprocalPhase_zero_of_not_coprime (q m n k : ℕ) [NeZero q] [NeZero m]
    (hmn : ¬m.Coprime n) (a : ℤ) :
    Kloosterman.reciprocalPhase (q * m) a (((k * n : ℕ) : ZMod (q * m))) = 0 := by
  have hunit : ¬IsUnit (((k * n : ℕ) : ZMod (q * m))) := by
    intro hu
    rw [Nat.cast_mul] at hu
    have hn := (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_right hu)
    exact hmn (hn.of_dvd_right (dvd_mul_left m q)).symm
  exact ite_eq_right hunit

theorem sharedWFFullProfileIntegrand_zero_of_not_coprime (Δ q₁ q₂ r₁ r₂ s m n J t : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero m]
    (hmn : ¬m.Coprime n) (a b₁ b₂ base h : ℤ) (rPhi r : ℕ) (M C : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (β γ : ℕ → ℂ) (p : ℝ × ℝ) (x v : ℝ) :
    sharedWFFullProfileIntegrand Δ q₁ q₂ r₁ r₂ s m n J t a b₁ b₂ base h rPhi r M C hw hL hR β γ p x v = 0 := by
  unfold sharedWFFullProfileIntegrand
  rw [sharedShort_reciprocalPhase_zero_of_not_coprime (q₂ * r₂) m n (Δ * (q₁ * r₁)) hmn]
  simp only [mul_zero, zero_mul]

end
end Erdos287.PairPrimeMoment
