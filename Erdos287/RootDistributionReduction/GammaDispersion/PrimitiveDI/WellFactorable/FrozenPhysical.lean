import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelFrozenSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortAuxClassTag (cl : SharedShortLabelClass) (G : ℝ) (q₁ q₂ : ℕ) : Prop :=
  Nat.gcd cl.overlap q₁ = cl.auxLeft ∧ Nat.gcd cl.overlap q₂ = cl.auxRight ∧ (Nat.gcd q₁ q₂ : ℝ) ≤ G

def sharedShortAuxClassCoefficient (cl : SharedShortLabelClass) (G : ℝ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (q₁ q₂ t n : ℕ) : ℂ :=
  if sharedShortAuxClassTag cl G q₁ q₂ then β q₁ q₂ t n else 0

def sharedShortFrozenPhysicalSource (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ) (Ns Hs : Finset ℕ)
    (dL dR m t ℓ q₁ q₂ r₁ r₂ : ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) : ℝ :=
  sharedShortNatSquaredSource (r₂ * m) ((q₂ / cl.auxRight) * dL)
    (Δ * ((q₁ / cl.auxLeft) * dR)) r₁ Ns Hs (t * ℓ)
    (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂)
    (sharedShortAuxClassCoefficient cl G β q₁ q₂ t) τ x y scale

theorem sharedShortFrozenPhysicalSource_nonneg (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ) (Ns Hs : Finset ℕ)
    (dL dR m t ℓ q₁ q₂ r₁ r₂ : ℕ) (hΔ : 0 < Δ) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hdL : 0 < dL) (hdR : 0 < dR) (ht : 0 < t) (hℓ : 0 < ℓ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    0 ≤ sharedShortFrozenPhysicalSource Δ cl G Ns Hs dL dR m t ℓ q₁ q₂ r₁ r₂ β τ x y scale :=
  sharedShortNatSquaredSource_nonneg _ _ _ _ Ns Hs _ _ (Nat.mul_pos ht hℓ)
    (sharedShortMappedClassPeriod_pos Δ cl.auxLeft cl.auxRight dL dR q₁ q₂ hΔ ha₁ ha₂ hdL hdR hq₁ hq₂) _ τ x y scale

theorem sharedShortFrozenPhysicalSource_of_not_tag (Δ : ℕ) (cl : SharedShortLabelClass) (G : ℝ)
    (Ns Hs : Finset ℕ) (dL dR m t ℓ q₁ q₂ r₁ r₂ : ℕ)
    (htag : ¬sharedShortAuxClassTag cl G q₁ q₂)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortFrozenPhysicalSource Δ cl G Ns Hs dL dR m t ℓ q₁ q₂ r₁ r₂ β τ x y scale = 0 := by
  unfold sharedShortFrozenPhysicalSource sharedShortAuxClassCoefficient
  rw [sharedShortNatSquaredSource_tag, ite_eq_right htag]

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff zeroModeFixedModulus sharedShortSquaredKernelSource

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelSquaredSource_frozen_physical (Ns Hs : Finset ℕ)
    (l z : ActualDensityLabel A e N Aux WF 1) (cl : SharedShortLabelClass)
    (hcl : actualSharedLabelClass l z = cl) {G : ℝ} (hG : (Nat.gcd l.val.1 z.val.1 : ℝ) ≤ G)
    (dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ (β l.val.1 z.val.1 t) τ x y scale).re =
      sharedShortFrozenPhysicalSource
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl G Ns Hs dL dR m t ℓ l.val.1 z.val.1 (l.val.2 / cl.mainLeft) (z.val.2 / cl.mainRight) β τ x y scale := by
  rw [actualSharedLabelSquaredSource_frozen Ns Hs l z cl hcl]
  have hg := congrArg SharedShortLabelClass.overlap hcl
  have ha₁ := congrArg SharedShortLabelClass.auxLeft hcl
  have ha₂ := congrArg SharedShortLabelClass.auxRight hcl
  change actualSharedLabelOverlap l z = cl.overlap at hg
  change Nat.gcd (actualSharedLabelOverlap l z) l.val.1 = cl.auxLeft at ha₁
  change Nat.gcd (actualSharedLabelOverlap l z) z.val.1 = cl.auxRight at ha₂
  rw [hg] at ha₁ ha₂
  have htag : sharedShortAuxClassTag cl G l.val.1 z.val.1 := ⟨ha₁, ha₂, hG⟩
  unfold sharedShortFrozenLabelSource sharedShortFrozenPhysicalSource sharedShortAuxClassCoefficient
  simp only [ite_eq_left htag]

end
end Erdos287.PairPrimeMoment
