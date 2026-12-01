module

public import Erdos287.MaassPoincare.CongruenceDomain
public import Erdos287.MaassPoincare.Parabolic
public import Erdos287.MaassPoincare.Translation

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open Matrix MeasureTheory

/-- The actual effective projection restricted to the level congruence group. -/
def gammaEffectiveProjection (N : ℕ) : CongruenceSubgroup.Gamma0 N →* effectiveGamma0 N where
  toFun g := ⟨effectiveProjection g.val, ⟨g.val, g.property, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _g _h := Subtype.ext (map_mul _ _ _)

lemma gammaEffectiveProjection_surjective (N : ℕ) : Function.Surjective (gammaEffectiveProjection N) := by
  rintro ⟨h, ⟨g, hg, he⟩⟩
  exact ⟨⟨g, hg⟩, Subtype.ext he⟩

@[simp] lemma gammaEffectiveProjection_smul {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    gammaEffectiveProjection N g • z = g.val • z := effectiveProjection_smul g.val z

lemma gammaEffectiveProjection_ker_le (N : ℕ) :
    (gammaEffectiveProjection N).ker ≤ infinitySubgroup N := by
  intro g hg
  have he : gammaEffectiveProjection N g = 1 := hg
  have hp := congrArg (fun h : effectiveGamma0 N => h.val.val) he
  have hsign := (modularProjective_eq_one_iff g.val).1 hp
  change g.val 1 0 = 0
  rcases hsign with hsign | hsign <;> rw [hsign] <;> simp

instance (N : ℕ) : ContinuousConstSMul (effectiveGamma0 N) UpperHalfPlane where
  continuous_const_smul g := by
    change Continuous (fun z : UpperHalfPlane => (g : effectiveModular) • z)
    exact continuous_const_smul _

/-- The effective width-one parabolic subgroup as the actual image of its integer matrix subgroup. -/
def effectiveInfinity (N : ℕ) : Subgroup (effectiveGamma0 N) :=
  (infinitySubgroup N).map (gammaEffectiveProjection N)

instance (N : ℕ) : ContinuousConstSMul (effectiveInfinity N) UpperHalfPlane where
  continuous_const_smul g := by
    change Continuous (fun z : UpperHalfPlane => (g : effectiveGamma0 N) • z)
    exact continuous_const_smul _

lemma effectiveInfinity_comap (N : ℕ) :
    (effectiveInfinity N).comap (gammaEffectiveProjection N) = infinitySubgroup N :=
  Subgroup.comap_map_eq_self (gammaEffectiveProjection_ker_le N)

/-- Every effective cusp stabilizer element acts by a unique integral horizontal translation. -/
lemma effectiveInfinity_exists_translation {N : ℕ} (h : effectiveInfinity N) :
    ∃ k : ℤ, ∀ z : UpperHalfPlane, h • z = (k : ℝ) +ᵥ z := by
  obtain ⟨g, hg, he⟩ := h.property
  have hc : g.val 1 0 = 0 := hg
  obtain ⟨k, hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
  refine ⟨k, fun z => ?_⟩
  change h.val • z = _
  rw [← he, gammaEffectiveProjection_smul, hk, UpperHalfPlane.modular_T_zpow_smul]

/-- The actual effective parabolic element with prescribed integer shift. -/
def infinityTranslation (N : ℕ) (k : ℤ) : effectiveInfinity N :=
  ⟨gammaEffectiveProjection N (translation N k),
    ⟨translation N k, by simp [infinitySubgroup, translation, ModularGroup.coe_T_zpow], rfl⟩⟩

@[simp] lemma infinityTranslation_smul (N : ℕ) (k : ℤ) (z : UpperHalfPlane) :
    infinityTranslation N k • z = (k : ℝ) +ᵥ z := by
  change gammaEffectiveProjection N (translation N k) • z = _
  rw [gammaEffectiveProjection_smul]
  exact UpperHalfPlane.modular_T_zpow_smul z k

abbrev EffectiveCuspCoset (N : ℕ) := Quotient (QuotientGroup.rightRel (effectiveInfinity N))

def effectiveCuspMap {N : ℕ} : CuspCoset N → EffectiveCuspCoset N :=
  Quotient.map (gammaEffectiveProjection N) (fun g h he => by
    apply QuotientGroup.rightRel_apply.mpr
    change gammaEffectiveProjection N h * (gammaEffectiveProjection N g)⁻¹ ∈ effectiveInfinity N
    rw [← map_inv, ← map_mul]
    exact ⟨h * g⁻¹, (cuspSetoid_iff_parabolic g h).1 he, rfl⟩)

lemma effectiveCuspMap_injective {N : ℕ} : Function.Injective (effectiveCuspMap (N := N)) := by
  intro q r
  induction q using Quotient.inductionOn with | h g =>
    induction r using Quotient.inductionOn with | h h =>
      intro he
      have hr := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
      change gammaEffectiveProjection N h * (gammaEffectiveProjection N g)⁻¹ ∈ effectiveInfinity N at hr
      rw [← map_inv, ← map_mul] at hr
      have hh : h * g⁻¹ ∈ infinitySubgroup N := by
        change h * g⁻¹ ∈ (effectiveInfinity N).comap (gammaEffectiveProjection N) at hr
        rwa [effectiveInfinity_comap] at hr
      exact Quotient.sound ((cuspSetoid_iff_parabolic g h).2 hh)

lemma effectiveCuspMap_surjective {N : ℕ} : Function.Surjective (effectiveCuspMap (N := N)) := by
  intro q
  induction q using Quotient.inductionOn with | h h =>
    obtain ⟨g, hg⟩ := gammaEffectiveProjection_surjective N h
    refine ⟨mkCoset g, ?_⟩
    change Quotient.mk _ (gammaEffectiveProjection N g) = Quotient.mk _ h
    rw [hg]

/-- The true matrix cusp cosets agree with the parabolic cosets in the effective group. -/
noncomputable def effectiveCuspEquiv (N : ℕ) : CuspCoset N ≃ EffectiveCuspCoset N :=
  Equiv.ofBijective effectiveCuspMap ⟨effectiveCuspMap_injective, effectiveCuspMap_surjective⟩

instance (N : ℕ) : Countable (EffectiveCuspCoset N) := effectiveCuspMap_surjective.countable

end Erdos287.MaassPoincare
