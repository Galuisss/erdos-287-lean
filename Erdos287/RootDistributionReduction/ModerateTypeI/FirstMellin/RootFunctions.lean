import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Split

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

 def typeIFirstRootPrincipal {ι : Type*} (S : Finset ι) (C : ι → ℂ) (ψ : 𝓢(ℝ, ℂ))
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (H : ℝ) (v : ℕ) : ℂ := by
  classical
  exact ∑ a ∈ S, C a * ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
    (Q : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / Q) * Kloosterman.reciprocalPhase Q (h * (c a : ℤ)) (v : ZMod Q)

 def typeIFirstRootRamanujan {ι : Type*} (S : Finset ι) (C : ι → ℂ) (ψ : 𝓢(ℝ, ℂ))
    (Q : ℕ) [NeZero Q] (H : ℝ) (v : ℕ) : ℂ := by
  classical
  exact ∑ a ∈ S, C a * ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
    unitRamanujanSchwartzFrequency ψ Q v h

private def canonicalIntErase (S : Finset ℤ) (a : ℤ) : Finset ℤ :=
  @Finset.erase ℤ (Classical.decEq ℤ) S a

private theorem erase_eq_canonical (D : DecidableEq ℤ) (S : Finset ℤ) (a : ℤ) :
    @Finset.erase ℤ D S a = canonicalIntErase S a :=
  congrArg (fun E : DecidableEq ℤ ↦ @Finset.erase ℤ E S a) (Subsingleton.elim _ _)

attribute [local irreducible] DIPoisson.finiteFrequencies unitSingleSchwartzFrequency
  unitRamanujanSchwartzFrequency Kloosterman.reciprocalPhase canonicalIntErase

 theorem typeIFirstRootCommon_split {ι : Type*} (S : Finset ι) (C : ι → ℂ) (ψ : 𝓢(ℝ, ℂ))
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (hc : ∀ a ∈ S, (c a).Coprime Q) (H : ℝ) (v : ℕ) :
    unitRootCommonTruncation S C ψ Q c H v =
      typeIFirstRootPrincipal S C ψ Q c H v - typeIFirstRootRamanujan S C ψ Q H v := by
  classical
  unfold unitRootCommonTruncation typeIFirstRootPrincipal typeIFirstRootRamanujan
  simp only [erase_eq_canonical]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sub, ← sum_sub_distrib]
  apply congrArg (fun z : ℂ ↦ C a * z)
  apply sum_congr rfl
  intro h hh
  exact unitSingleSchwartzFrequency_singleton_split ψ Q (c a) v (hc a ha) h

end

end Erdos287.PairPrimeMoment
