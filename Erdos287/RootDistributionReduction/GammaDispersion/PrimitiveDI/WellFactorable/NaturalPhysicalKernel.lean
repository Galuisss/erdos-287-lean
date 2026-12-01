import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenSmoothing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedArithmetic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order sharedShortProductColumn typeISecondNativeKernel

def sharedShortNatPhysicalKernel (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (Cs : Finset ℕ+)
    (u v : ℕ) (w : ℤ) : ℂ :=
  if hv : 0 < v then
    ∑ c ∈ Cs, g ((c : ℝ) / C) *
      ∑' r : ℤ, typeISecondNativeKernel c (⟨v, hv⟩ : ℕ+) u w r * ψ ((r : ℝ) / D)
  else 0

theorem sharedShortNatPhysicalKernel_eq (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (Cs : Finset ℕ+)
    (u : ℕ) (v : ℕ+) (w : ℤ) :
    sharedShortNatPhysicalKernel ψ g D C Cs u v w =
      ∑ c ∈ Cs, g ((c : ℝ) / C) *
        ∑' r : ℤ, typeISecondNativeKernel c v u w r * ψ ((r : ℝ) / D) := by
  rcases v with ⟨v, hv⟩
  change sharedShortNatPhysicalKernel ψ g D C Cs u v w = _
  rw [sharedShortNatPhysicalKernel, dif_pos hv]

theorem sharedShortFrozenSmoothedSource_eq_nat_kernel (D C : ℝ) (Δ : ℕ)
    (cl : SharedShortLabelClass) (G : ℝ) (Ns Hs K : Finset ℕ) (W : Finset ℤ)
    (dL dR t ℓ q₁ q₂ : ℕ) (hΔ : 0 < Δ) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (haΔ : cl.auxLeft ∣ Δ) (hdL : 0 < dL) (hdR : 0 < dR) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) :
    sharedShortFrozenSmoothedSource D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y (a * t) =
      ∑ k ∈ K, ∑ w ∈ W,
        sharedShortProductColumn Ns Hs (t * ℓ * sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂)
          (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂)
          (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y (a * t) k w *
          sharedShortNatPhysicalKernel (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
            D C (typeISecondCompactPNats C) (((Δ / cl.auxLeft) * dR) * (q₁ * k)) ((q₂ / cl.auxRight) * dL) w := by
  by_cases htag : sharedShortAuxClassTag cl G q₁ q₂
  · have hdiv₁ : cl.auxLeft ∣ q₁ := htag.1 ▸ Nat.gcd_dvd_right cl.overlap q₁
    have hdiv₂ : cl.auxRight ∣ q₂ := htag.2.1 ▸ Nat.gcd_dvd_right cl.overlap q₂
    have hu : 0 < Δ * ((q₁ / cl.auxLeft) * dR) := Nat.mul_pos hΔ
      (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hq₁ hdiv₁) ha₁) hdR)
    have hv : 0 < (q₂ / cl.auxRight) * dL :=
      Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hq₂ hdiv₂) ha₂) hdL
    unfold sharedShortFrozenSmoothedSource sharedShortSmoothedProductSource
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro w hw
    have he := sharedShortNatPhysicalKernel_eq (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondCompactPNats C) (((Δ / cl.auxLeft) * dR) * (q₁ * k)) (((q₂ / cl.auxRight) * dL).toPNat') w
    simp only [PNat.toPNat'_coe hv] at he
    rw [he, PNat.toPNat'_coe hu, sharedShort_scaled_aux_level Δ q₁ cl.auxLeft dR k haΔ hdiv₁]
  · rw [sharedShortFrozenSmoothedSource_of_not_tag D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y (a * t) htag]
    unfold sharedShortAuxClassCoefficient
    simp only [ite_eq_right htag, sharedShortProductColumn_zero, zero_mul, sum_const_zero]

end
end Erdos287.PairPrimeMoment
