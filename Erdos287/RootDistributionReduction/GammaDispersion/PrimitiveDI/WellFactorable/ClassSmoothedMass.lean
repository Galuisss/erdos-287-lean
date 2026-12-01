import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassAnnuliSmoothing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.UniformProductSupport

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical
attribute [local irreducible] sieveDimension M26 zeroModeFixedModulus
variable {n : ℕ} {A : IntegerTemplate sieveDimension} {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension}

def actualSharedClassSmoothedMass (mainBlock S V Kt ℓ : ℕ) (Qs Ns Hs : Finset ℕ) (dL dR : ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (Y : ℕ) (G : ℝ) (cl : SharedShortLabelClass) : ℝ :=
  let R₀ := (2 : ℝ) ^ mainBlock / S
  let D := R₀ / (2 * cl.mainLeft)
  let C := (R₀ / (2 * cl.mainRight)) * V
  let Δ := A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap
  ‖sharedShortFrozenSmoothedFamily D C Δ cl G Qs (sharedShortUniformProductLevels V) Kt ℓ Ns Hs
    (sharedShortUniformFrequencies a Kt V Y) dL dR β τ x y a‖ +
  ‖sharedShortFrozenSmoothedFamily D (2 * C) Δ cl G Qs (sharedShortUniformProductLevels V) Kt ℓ Ns Hs
    (sharedShortUniformFrequencies a Kt V Y) dL dR β τ x y a‖

theorem actualSharedClassSmoothedMass_nonneg (mainBlock S V Kt ℓ : ℕ) (Qs Ns Hs : Finset ℕ) (dL dR : ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (Y : ℕ) (G : ℝ) (cl : SharedShortLabelClass) :
    0 ≤ actualSharedClassSmoothedMass (A := A) (e := e) mainBlock S V Kt ℓ Qs Ns Hs dL dR β τ x y a Y G cl :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

end
end Erdos287.PairPrimeMoment
