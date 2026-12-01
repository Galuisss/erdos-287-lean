import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenJoined

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sharedShortProductColumn

theorem sharedShortAuxClassColumn_nonzero_tag (cl : SharedShortLabelClass) (G : ℝ)
    (Ns Hs : Finset ℕ) (base J : ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ)
    (q₁ q₂ t : ℕ) (τ x y : ℝ) (scale : ℤ) (k : ℕ) (w : ℤ)
    (hne : sharedShortProductColumn Ns Hs base J (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y scale k w ≠ 0) :
    sharedShortAuxClassTag cl G q₁ q₂ := by
  by_contra htag
  apply hne
  unfold sharedShortAuxClassCoefficient
  rw [sharedShortProductColumn_tag, ite_eq_right htag]

theorem sharedShortAuxClass_product_le (cl : SharedShortLabelClass) (G : ℝ) (q₁ q₂ Q : ℕ)
    (hg : 0 < cl.overlap) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₂Q : q₂ ≤ 2 * Q)
    (htag : sharedShortAuxClassTag cl G q₁ q₂) : cl.auxLeft * cl.auxRight ≤ 2 * cl.overlap * Q := by
  calc
    _ = Nat.gcd cl.overlap q₁ * Nat.gcd cl.overlap q₂ := by rw [htag.1, htag.2.1]
    _ ≤ cl.overlap * Nat.gcd q₁ q₂ := sharedShort_gcd_halves_mul_le _ _ _ hg hq₁ hq₂
    _ ≤ cl.overlap * q₂ := Nat.mul_le_mul_left _ (Nat.gcd_le_right q₁ hq₂)
    _ ≤ cl.overlap * (2 * Q) := Nat.mul_le_mul_left _ hq₂Q
    _ = _ := by ring

theorem sharedShort_mapped_uv_product (Δ a₁ a₂ dL dR q₁ q₂ k : ℕ)
    (ha₁ : a₁ ∣ Δ) (ha₂ : a₂ ∣ q₂) :
    ((((Δ / a₁) * dR) * (q₁ * k)) * ((q₂ / a₂) * dL)) * (a₁ * a₂) =
      Δ * dL * dR * q₁ * q₂ * k := by
  calc
    _ = (a₁ * (Δ / a₁)) * dL * dR * q₁ * (a₂ * (q₂ / a₂)) * k := by ring
    _ = _ := by rw [Nat.mul_div_cancel' ha₁, Nat.mul_div_cancel' ha₂]

end
end Erdos287.PairPrimeMoment
