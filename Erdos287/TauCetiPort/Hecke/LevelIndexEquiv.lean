/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.EffectiveLevel

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare CongruenceSubgroup
open scoped MatrixGroups

noncomputable section

lemma effectiveProjection_ker_le_Gamma0 (M : ℕ) : effectiveProjection.ker ≤ Gamma0 M := by
  intro γ hγ
  have he : modularProjective γ = 1 := congrArg (fun g : effectiveModular => g.val) hγ
  rcases (modularProjective_eq_one_iff γ).mp he with rfl | rfl
  · exact (Gamma0 M).one_mem
  · apply Gamma0_mem.mpr
    simp

lemma effectiveGamma0_comap (M : ℕ) :
    (effectiveGamma0 M).comap effectiveProjection = Gamma0 M :=
  Subgroup.comap_map_eq_self (effectiveProjection_ker_le_Gamma0 M)

/-- Removing the central sign preserves the actual finite cover fibre. -/
def levelIndexEquiv (N p : ℕ) : LevelIndex N p ≃ EffectiveLevelIndex N (N * p) := by
  let f : LevelIndex N p → EffectiveLevelIndex N (N * p) :=
    Quotient.map' (gammaEffectiveProjection N) (fun a b hab => by
      apply QuotientGroup.leftRel_apply.mpr
      have hi' : a⁻¹ * b ∈ (Gamma0 (N * p)).subgroupOf (Gamma0 N) :=
        QuotientGroup.leftRel_apply.mp hab
      have hi : (a.val)⁻¹ * b.val ∈ Gamma0 (N * p) := hi'
      have hm : effectiveProjection (a.val⁻¹ * b.val) ∈ effectiveGamma0 (N * p) :=
        Subgroup.mem_map_of_mem effectiveProjection hi
      change ((gammaEffectiveProjection N a).val)⁻¹ * (gammaEffectiveProjection N b).val ∈
        effectiveGamma0 (N * p)
      change (effectiveProjection a.val)⁻¹ * effectiveProjection b.val ∈ effectiveGamma0 (N * p)
      simpa only [map_mul, map_inv] using hm)
  apply Equiv.ofBijective f
  constructor
  · intro q r he
    induction q using Quotient.inductionOn with | h a =>
      induction r using Quotient.inductionOn with | h b =>
        apply Quotient.sound
        apply QuotientGroup.leftRel_apply.mpr
        have hi := QuotientGroup.eq.mp he
        change ((gammaEffectiveProjection N a).val)⁻¹ * (gammaEffectiveProjection N b).val ∈
          effectiveGamma0 (N * p) at hi
        change (effectiveProjection a.val)⁻¹ * effectiveProjection b.val ∈ effectiveGamma0 (N * p) at hi
        have hi' : effectiveProjection (a.val⁻¹ * b.val) ∈ effectiveGamma0 (N * p) := by
          simpa only [map_mul, map_inv] using hi
        change a.val⁻¹ * b.val ∈ Gamma0 (N * p)
        rw [← effectiveGamma0_comap (N * p)]
        exact hi'
  · intro q
    induction q using Quotient.inductionOn with | h γ =>
      obtain ⟨δ, rfl⟩ := gammaEffectiveProjection_surjective N γ
      exact ⟨QuotientGroup.mk δ, rfl⟩

@[simp] theorem levelIndexEquiv_mk (N p : ℕ) (γ : Gamma0 N) :
    levelIndexEquiv N p (QuotientGroup.mk γ) = QuotientGroup.mk (gammaEffectiveProjection N γ) := rfl

theorem levelIndex_card (N p : ℕ) :
    Nat.card (LevelIndex N p) = Nat.card (EffectiveLevelIndex N (N * p)) :=
  Nat.card_congr (levelIndexEquiv N p)

end

end Erdos287.TauCetiPort.Hecke
