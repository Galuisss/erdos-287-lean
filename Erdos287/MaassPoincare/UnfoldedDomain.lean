module

public import Erdos287.MaassPoincare.StandardStrip

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

noncomputable section

def cuspRepresentative {N : ℕ} (q : CuspCoset N) : effectiveGamma0 N :=
  gammaEffectiveProjection N (representative q)

lemma cuspRepresentative_class {N : ℕ} (q : CuspCoset N) :
    (Quotient.mk _ (cuspRepresentative q) : EffectiveCuspCoset N) = effectiveCuspMap q := by
  exact congrArg effectiveCuspMap (Quotient.out_eq q)

@[simp] lemma cuspRepresentative_smul {N : ℕ} (q : CuspCoset N) (z : UpperHalfPlane) :
    cuspRepresentative q • z = (representative q).val • z := gammaEffectiveProjection_smul _ z

/-- The genuine cusp-unfolded congruence domain, using the same matrices as the Poincaré summands. -/
def unfoldedDomain (N : ℕ) : Set UpperHalfPlane :=
  ⋃ q : CuspCoset N, cuspRepresentative q • congruenceDomain N

lemma isOpen_unfoldedDomain (N : ℕ) : IsOpen (unfoldedDomain N) :=
  isOpen_iUnion (fun q => (isOpen_congruenceDomain N).smul (cuspRepresentative q))

lemma cusp_cell_intertwining {N : ℕ} (h : effectiveInfinity N) (p q : CuspCoset N)
    (w v : UpperHalfPlane) (hw : w ∈ congruenceDomain N) (hv : v ∈ congruenceDomain N)
    (he : ((h : effectiveGamma0 N) * cuspRepresentative p) • w = cuspRepresentative q • v) :
    h = 1 ∧ p = q := by
  have hact : ((cuspRepresentative q)⁻¹ * (h : effectiveGamma0 N) * cuspRepresentative p) • w = v := by
    have he' : (h : effectiveGamma0 N) • (cuspRepresentative p • w) = cuspRepresentative q • v := by
      simpa only [mul_smul] using he
    simp only [mul_smul]
    rw [he', inv_smul_smul]
  have hcell := congruenceDomain_unique
    ((cuspRepresentative q)⁻¹ * (h : effectiveGamma0 N) * cuspRepresentative p) w hw
    (by rw [hact]; exact hv)
  have hrep : (h : effectiveGamma0 N) * cuspRepresentative p = cuspRepresentative q := by
    have hh := congrArg (fun g : effectiveGamma0 N => cuspRepresentative q * g) hcell
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using hh
  have hpq : p = q := by
    apply effectiveCuspMap_injective
    rw [← cuspRepresentative_class, ← cuspRepresentative_class]
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [← hrep, mul_inv_cancel_right]
    exact h.property
  refine ⟨?_, hpq⟩
  cases hpq
  have hh : (h : effectiveGamma0 N) = 1 :=
    mul_right_cancel (show (h : effectiveGamma0 N) * cuspRepresentative p =
      1 * cuspRepresentative p by simpa only [one_mul] using hrep)
  exact Subtype.ext hh

lemma unfoldedDomain_pieces_disjoint (N : ℕ) :
    Pairwise (fun p q : CuspCoset N => Disjoint
      (cuspRepresentative p • congruenceDomain N) (cuspRepresentative q • congruenceDomain N)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro z hp hq
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨v, hv, he⟩ := hq
  have hh : (((1 : effectiveInfinity N) : effectiveGamma0 N) * cuspRepresentative p) • w =
      cuspRepresentative q • v := by
    change ((1 : effectiveGamma0 N) * cuspRepresentative p) • w = cuspRepresentative q • v
    simpa only [one_mul] using he.symm
  exact hpq (cusp_cell_intertwining 1 p q w v hw hv hh).2

lemma unfoldedDomain_unique {N : ℕ} (h : effectiveInfinity N) (z : UpperHalfPlane)
    (hz : z ∈ unfoldedDomain N) (hhz : h • z ∈ unfoldedDomain N) : h = 1 := by
  obtain ⟨p, hp⟩ := mem_iUnion.mp hz
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp hhz
  obtain ⟨v, hv, he⟩ := hq
  have hh : ((h : effectiveGamma0 N) * cuspRepresentative p) • w = cuspRepresentative q • v := by
    rw [mul_smul]
    change cuspRepresentative q • v = (h : effectiveGamma0 N) • (cuspRepresentative p • w) at he
    exact he.symm
  exact (cusp_cell_intertwining h p q w v hw hv hh).1

lemma unfoldedDomain_ae_covers (N : ℕ) :
    ∀ᵐ z : UpperHalfPlane ∂volume, ∃ h : effectiveInfinity N, h • z ∈ unfoldedDomain N := by
  filter_upwards [congruenceDomain_ae_covers N] with z hz
  obtain ⟨g, hg⟩ := hz
  let qe : EffectiveCuspCoset N := Quotient.mk _ g⁻¹
  let q := (effectiveCuspEquiv N).symm qe
  have hq : effectiveCuspMap q = qe := (effectiveCuspEquiv N).apply_symm_apply qe
  have he : (Quotient.mk _ g⁻¹ : EffectiveCuspCoset N) = Quotient.mk _ (cuspRepresentative q) := by
    rw [cuspRepresentative_class]
    exact hq.symm
  have hmem : cuspRepresentative q * g ∈ effectiveInfinity N := by
    have hh := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    simpa only [inv_inv] using hh
  let h : effectiveInfinity N := ⟨cuspRepresentative q * g, hmem⟩
  refine ⟨h, mem_iUnion.mpr ⟨q, ?_⟩⟩
  exact ⟨g • z, hg, by simp only [h, Subgroup.mk_smul, mul_smul]⟩

/-- Unfolding all actual Poincaré cusp cosets gives a fundamental domain of the actual effective
parabolic group, so invariant integrals equal the corresponding standard-strip integrals. -/
lemma isFundamentalDomain_unfoldedDomain (N : ℕ) :
    IsFundamentalDomain (effectiveInfinity N) (unfoldedDomain N) volume := by
  apply IsFundamentalDomain.mk'' (isOpen_unfoldedDomain N).measurableSet.nullMeasurableSet
    (unfoldedDomain_ae_covers N)
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    exact hh (unfoldedDomain_unique h w hw hz')
  · intro h
    exact (measurePreserving_smul h volume).quasiMeasurePreserving

end

end Erdos287.MaassPoincare
