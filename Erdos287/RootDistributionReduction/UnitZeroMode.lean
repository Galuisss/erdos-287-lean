import Erdos287.RootDistributionReduction.UnitMeanLift
import Erdos287.RootDistributionReduction.UnitPairTruncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local instance] lcmNeZero

def unitRawCompletedRootPair (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) : ℂ :=
  ∑ u : (ZMod (Nat.lcm q₁ q₂))ˣ,
    shortResidueProfile V₁ β₁ q₁ ((c₁ : ZMod q₁) *
      (ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) (↑u⁻¹ : ZMod (Nat.lcm q₁ q₂))) *
    shortResidueProfile V₂ (fun v ↦ star (β₂ v)) q₂ ((c₂ : ZMod q₂) *
      (ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) (↑u⁻¹ : ZMod (Nat.lcm q₁ q₂)))

/-- The true zero mode separates the raw short-profile correlation and
the exact principal-character correction at the actual lcm modulus. -/
theorem unitCompletedRootPair_zero_mode (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0 =
      unitRawCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ -
        ((Nat.lcm q₁ q₂).totient : ℂ) * unitShortMean V₁ β₁ q₁ * star (unitShortMean V₂ β₂ q₂) := by
  classical
  let L := Nat.lcm q₁ q₂
  let F₁ := fun u : (ZMod L)ˣ ↦ shortResidueProfile V₁ β₁ q₁
    ((c₁ : ZMod q₁) * (ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) (↑u⁻¹ : ZMod L))
  let F₂ := fun u : (ZMod L)ˣ ↦ shortResidueProfile V₂ (fun v ↦ star (β₂ v)) q₂
    ((c₂ : ZMod q₂) * (ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) (↑u⁻¹ : ZMod L))
  let μ₁ := unitShortMean V₁ β₁ q₁
  let μ₂ := star (unitShortMean V₂ β₂ q₂)
  have hL : (L.totient : ℂ) ≠ 0 := by
    simpa only [ZMod.card_units_eq_totient] using
      (show (Fintype.card (ZMod L)ˣ : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  have hm₁ := unitShortMean_lifted V₁ β₁ q₁ L c₁ (Nat.dvd_lcm_left q₁ q₂) hc₁
  have hm₂ := unitShortMean_lifted V₂ (fun v ↦ star (β₂ v)) q₂ L c₂ (Nat.dvd_lcm_right q₁ q₂) hc₂
  rw [unitShortMean_star] at hm₂
  have hs₁ : (∑ u : (ZMod L)ˣ, F₁ u) = (L.totient : ℂ) * μ₁ := by
    have h := congrArg (fun z : ℂ ↦ (L.totient : ℂ) * z) hm₁
    simpa only [← mul_assoc, mul_inv_cancel₀ hL, one_mul] using h
  have hs₂ : (∑ u : (ZMod L)ˣ, F₂ u) = (L.totient : ℂ) * μ₂ := by
    have h := congrArg (fun z : ℂ ↦ (L.totient : ℂ) * z) hm₂
    simpa only [← mul_assoc, mul_inv_cancel₀ hL, one_mul] using h
  have hu₁ (u : (ZMod L)ˣ) : IsUnit ((c₁ : ZMod q₁) *
      (ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) (↑u⁻¹ : ZMod L)) :=
    ((ZMod.isUnit_iff_coprime c₁ q₁).mpr hc₁).mul (ZMod.unitsMap (Nat.dvd_lcm_left q₁ q₂) u⁻¹).isUnit
  have hu₂ (u : (ZMod L)ˣ) : IsUnit ((c₂ : ZMod q₂) *
      (ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) (↑u⁻¹ : ZMod L)) :=
    ((ZMod.isUnit_iff_coprime c₂ q₂).mpr hc₂).mul (ZMod.unitsMap (Nat.dvd_lcm_right q₁ q₂) u⁻¹).isUnit
  simp only [unitCompletedRootPair, Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul,
    unitCenteredShortProfile, hu₁, hu₂, ite_true, unitShortMean_star]
  change (∑ u : (ZMod L)ˣ, (F₁ u - μ₁) * (F₂ u - μ₂)) =
    (∑ u : (ZMod L)ˣ, F₁ u * F₂ u) - (L.totient : ℂ) * μ₁ * μ₂
  calc
    _ = ∑ u : (ZMod L)ˣ, (F₁ u * F₂ u - F₁ u * μ₂ - μ₁ * F₂ u + μ₁ * μ₂) := by
      apply sum_congr rfl
      intro u hu
      ring
    _ = (∑ u : (ZMod L)ˣ, F₁ u * F₂ u) - (∑ u : (ZMod L)ˣ, F₁ u) * μ₂ -
        μ₁ * (∑ u : (ZMod L)ˣ, F₂ u) + (L.totient : ℂ) * μ₁ * μ₂ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
        card_univ, nsmul_eq_mul, ZMod.card_units_eq_totient]
    _ = _ := by rw [hs₁, hs₂]; ring

end

end Erdos287.PairPrimeMoment
