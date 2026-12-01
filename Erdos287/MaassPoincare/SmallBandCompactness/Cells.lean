module

public import Erdos287.SpectralGap.CuspCoreGeometry

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set
open scoped Pointwise

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma congruenceCells_pairwiseDisjoint (N : ℕ) :
    Pairwise (fun p q : CongruenceCoset N =>
      Disjoint (p.out • ModularGroup.fdo) (q.out • ModularGroup.fdo)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  rintro z ⟨u, hu, huz⟩ ⟨v, hv, hvz⟩
  change p.out • u = z at huz
  change q.out • v = z at hvz
  have hact : (q.out⁻¹ * p.out) • u = v := by
    rw [mul_smul, huz, ← hvz, inv_smul_smul]
  have he := effective_fdo_unique (q.out⁻¹ * p.out) u hu (by rw [hact]; exact hv)
  have hout : p.out = q.out := by
    have hh := congrArg (fun g : effectiveModular => q.out * g) he
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using hh
  apply hpq
  calc
    p = congruenceClass p.out := (Quotient.out_eq p).symm
    _ = congruenceClass q.out := congrArg congruenceClass hout
    _ = q := Quotient.out_eq q

lemma integral_cell_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : effectiveModular) (D : Set UpperHalfPlane) (f : UpperHalfPlane → E) :
    (∫ z in D, f (g • z)) = ∫ z in g • D, f z := by
  have hm := (effective_measurePreserving g).restrict_image_emb (measurableEmbedding_const_smul g) D
  rw [Set.image_smul] at hm
  exact hm.integral_comp (measurableEmbedding_const_smul g) f

lemma integrable_cell_pullback_iff {E : Type*} [NormedAddCommGroup E]
    (g : effectiveModular) (D : Set UpperHalfPlane) (f : UpperHalfPlane → E) :
    IntegrableOn (fun z => f (g • z)) D ↔ IntegrableOn f (g • D) := by
  have hm := (effective_measurePreserving g).restrict_image_emb (measurableEmbedding_const_smul g) D
  rw [Set.image_smul] at hm
  exact hm.integrable_comp_emb (measurableEmbedding_const_smul g)

/-- Exact cell integration: no covering multiplicity enters the sharp cusp energy coefficient. -/
lemma integral_congruenceDomain_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {N : ℕ} {f : UpperHalfPlane → E} (hf : IntegrableOn f (congruenceDomain N)) :
    (∫ z in congruenceDomain N, f z) =
      ∑' q : CongruenceCoset N, ∫ z in ModularGroup.fdo, f (q.out • z) := by
  unfold congruenceDomain
  rw [integral_iUnion
    (fun q : CongruenceCoset N => (ModularGroup.isOpen_fdo.smul q.out).measurableSet)
    (congruenceCells_pairwiseDisjoint N) hf]
  exact tsum_congr (fun q => (integral_cell_pullback q.out ModularGroup.fdo f).symm)

end

end Erdos287.MaassPoincare.SmallBandCompactness
