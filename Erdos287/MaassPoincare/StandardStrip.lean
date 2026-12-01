module

public import Erdos287.MaassPoincare.EffectiveCusp

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

/-- The actual width-one standard cusp strip, with a half-open horizontal interval. -/
def standardStrip : Set UpperHalfPlane := {z | 0 ≤ z.re ∧ z.re < 1}

lemma measurableSet_standardStrip : MeasurableSet standardStrip :=
  (isClosed_le continuous_const UpperHalfPlane.continuous_re).measurableSet.inter
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const).measurableSet

lemma standardStrip_covers (N : ℕ) (z : UpperHalfPlane) :
    ∃ h : effectiveInfinity N, h • z ∈ standardStrip := by
  refine ⟨infinityTranslation N (-⌊z.re⌋), ?_⟩
  change 0 ≤ (infinityTranslation N (-⌊z.re⌋) • z).re ∧
    (infinityTranslation N (-⌊z.re⌋) • z).re < 1
  rw [infinityTranslation_smul, UpperHalfPlane.vadd_re]
  push_cast
  constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]

lemma standardStrip_unique {N : ℕ} (h : effectiveInfinity N) (z : UpperHalfPlane)
    (hz : z ∈ standardStrip) (hh : h • z ∈ standardStrip) : h = 1 := by
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
  change 0 ≤ (h • z).re ∧ (h • z).re < 1 at hh
  rw [hk, UpperHalfPlane.vadd_re] at hh
  rcases hz with ⟨hz0, hz1⟩
  have hlo : (-1 : ℝ) < k := by linarith [hh.1]
  have hhi : (k : ℝ) < 1 := by linarith [hh.2]
  have hk0 : k = 0 := by
    have hl : (-1 : ℤ) < k := by exact_mod_cast hlo
    have hu : k < (1 : ℤ) := by exact_mod_cast hhi
    omega
  apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
  intro w
  rw [hk, hk0, Int.cast_zero, zero_vadd, one_smul]

/-- The real standard strip is a fundamental domain for the true effective parabolic subgroup. -/
lemma isFundamentalDomain_standardStrip (N : ℕ) :
    IsFundamentalDomain (effectiveInfinity N) standardStrip volume := by
  apply IsFundamentalDomain.mk'' measurableSet_standardStrip.nullMeasurableSet
    (Filter.Eventually.of_forall (standardStrip_covers N))
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    exact hh (standardStrip_unique h w hw hz')
  · intro h
    exact (measurePreserving_smul h volume).quasiMeasurePreserving

end Erdos287.MaassPoincare
