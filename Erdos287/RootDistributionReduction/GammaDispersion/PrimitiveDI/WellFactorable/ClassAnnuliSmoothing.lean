import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalAnnuliBudget
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassFamilySmoothing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelPhysicalAnnuli

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff zeroModeFixedModulus actualSharedLabelSquaredSource
  sharedShortFrozenPhysicalSource sharedShortFrozenSmoothedSource sharedShortFrozenSmoothedFamily

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelSquaredSource_annuli_M26
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
    (cl : SharedShortLabelClass) (hg : 0 < cl.overlap) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hcl : ∀ p ∈ P, actualSharedLabelClass p.1 p.2 = cl) {G : ℝ}
    (hG : ∀ p ∈ P, (Nat.gcd p.1.val.1 p.2.val.1 : ℝ) ≤ G)
    (hb₁ : 0 < cl.mainLeft) (hb₂ : 0 < cl.mainRight) (mainBlock S : ℕ) (hS : 0 < S)
    (Qs : Finset ℕ) (hQs : ∀ q ∈ Qs, 0 < q)
    (haux : ∀ p ∈ P, p.1.val.1 ∈ Qs ∧ p.2.val.1 ∈ Qs)
    (hband : ∀ p ∈ P, actualSharedLabelDyadicBand mainBlock S p.1 ∧ actualSharedLabelDyadicBand mainBlock S p.2)
    (Ms : Finset ℕ+) (Ns Hs K : Finset ℕ) (W : Finset ℤ) (Kt : ℕ) (dL dR ℓ : ℕ+)
    (V : ℝ) (hV : 0 < V) (hMs : ∀ m ∈ Ms, V ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * V)
    (hCcap : 8 * ((((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainRight)) * V) ≤ N ^ (3 : ℕ))
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (hK : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, ∀ t ∈ Icc 1 Kt,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂), p.1 * p.2 ∈ K)
    (hW : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, ∀ t ∈ Icc 1 Kt,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂),
      ∀ hp ∈ typeIISharedPairs Hs (sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂),
        (a * t) * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ t ∈ Icc 1 Kt, ∑ p ∈ P, ∑ m ∈ Ms, (actualSharedLabelSquaredSource Ns Hs p.1 p.2 dL dR m t ℓ
      (β p.1.val.1 p.2.val.1 t) τ x y (a * t)).re) ≤
      N ^ DITail.omega * (‖sharedShortFrozenSmoothedFamily (((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainLeft)) ((((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainRight)) * V)
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl G Qs K Kt ℓ Ns Hs W dL dR β τ x y a‖ +
      ‖sharedShortFrozenSmoothedFamily (((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainLeft)) (2 * ((((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainRight)) * V))
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl G Qs K Kt ℓ Ns Hs W dL dR β τ x y a‖) := by
  let R₀ := (2 : ℝ) ^ mainBlock / S
  let D₁ := R₀ / (2 * cl.mainLeft)
  let D₂ := R₀ / (2 * cl.mainRight)
  let C₀ := D₂ * V
  have hR : 0 < R₀ := div_pos (by positivity) (by exact_mod_cast hS)
  have hD₁ : 0 < D₁ := div_pos hR (by positivity)
  have hD₂ : 0 < D₂ := div_pos hR (by positivity)
  have hC₀ : 0 < C₀ := mul_pos hD₂ hV
  apply actualSharedLabelSquaredSource_class_family_smooth P cl hg ha₁ ha₂ hcl hG Qs
    (sharedShortPhysicalRSet D₁) (sharedShortPhysicalRSet D₂) hQs
    (actualSharedDividedLabelPair_annuli P cl hcl hb₁ hb₂ mainBlock S hS Qs haux hband)
    Ms Ns Hs K W Kt dL dR ℓ hD₁ hC₀ (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _)
    (sharedShortPhysicalCSet C₀)
    (fun r hr ↦ (sharedShortPhysicalRSet_mem hD₁.le r).mp hr)
    (fun c hc ↦ (sharedShortPhysicalCSet_mem hC₀.le c).mp hc)
    (fun r hr m hm ↦ sharedShortPhysicalCSet_product hD₂ hV r m hr (hMs m hm))
    (sharedShortPhysicalCSet_divisor_M26 hN hC₀.le hCcap) β τ x y a hK hW

end
end Erdos287.PairPrimeMoment
