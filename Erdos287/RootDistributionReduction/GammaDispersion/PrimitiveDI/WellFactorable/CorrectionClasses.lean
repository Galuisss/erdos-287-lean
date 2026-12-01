import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootCorrection
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.QuotientClasses

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sharedWFRootCorrection_complete_classes (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (ht : 0 < t)
    (a b₁ b₂ m₀ : ℤ) (h h' s s' n₂ n₂' : ℕ)
    (hs : (n₁ : ℤ) - n₂ = (s : ℤ) * t) (hs' : (n₁ : ℤ) - n₂' = (s' : ℤ) * t)
    (hn : n₂ ≡ n₂' [MOD t * ℓ * (Δ * q₁ * q₂)])
    (hh : h ≡ h' [MOD Δ * q₁ * q₂]) :
    sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ h s n₂ =
      sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ h' s' n₂' := by
  let D := Δ * q₁ * q₂
  have htD : t * D ∣ t * ℓ * D := ⟨ℓ, by ring⟩
  have hsD : s ≡ s' [MOD D] := sharedShort_quotient_nat_class n₁ n₂ n₂' s s' t D ht hs hs'
    (hn.of_dvd htD)
  have hnD : n₂ ≡ n₂' [MOD D] := hn.of_dvd (dvd_mul_left D (t * ℓ))
  apply sharedWFRootCorrection_congr Δ q₁ q₂ r₁ r₂ n₁ D
    (dvd_mul_of_dvd_left (dvd_mul_right Δ q₁) q₂)
    ((dvd_mul_left q₁ Δ).trans (dvd_mul_right (Δ * q₁) q₂)) (dvd_mul_left q₂ (Δ * q₁))
  · simpa only [Int.cast_natCast] using (ZMod.natCast_eq_natCast_iff h h' D).mpr hh
  · exact (ZMod.natCast_eq_natCast_iff s s' D).mpr hsD
  · exact (ZMod.natCast_eq_natCast_iff n₂ n₂' D).mpr hnD

end

end Erdos287.PairPrimeMoment
