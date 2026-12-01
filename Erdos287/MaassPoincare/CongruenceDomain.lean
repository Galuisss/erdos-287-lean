module

public import Erdos287.MaassPoincare.ModularDomain

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

noncomputable section

abbrev CongruenceCoset (N : ℕ) := Quotient (QuotientGroup.rightRel (effectiveGamma0 N))

def congruenceClass {N : ℕ} (g : effectiveModular) : CongruenceCoset N := Quotient.mk _ g

instance (N : ℕ) : Countable (CongruenceCoset N) :=
  Quotient.mk_surjective.countable

instance (N : ℕ) [NeZero N] : Finite (CongruenceCoset N) :=
  (QuotientGroup.quotientRightRelEquivQuotientLeftRel (effectiveGamma0 N)).finite_iff.mpr inferInstance

/-- A concrete `Γ₀(N)` domain, a finite union of true modular cells over right-coset representatives. -/
def congruenceDomain (N : ℕ) : Set UpperHalfPlane :=
  ⋃ q : CongruenceCoset N, q.out • ModularGroup.fdo

lemma isOpen_congruenceDomain (N : ℕ) : IsOpen (congruenceDomain N) :=
  isOpen_iUnion (fun q => ModularGroup.isOpen_fdo.smul q.out)

lemma congruenceDomain_unique {N : ℕ} (h : effectiveGamma0 N) (z : UpperHalfPlane)
    (hz : z ∈ congruenceDomain N) (hhz : h • z ∈ congruenceDomain N) : h = 1 := by
  obtain ⟨p, hp⟩ := mem_iUnion.mp hz
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp hhz
  obtain ⟨v, hv, he⟩ := hq
  change q.out • v = (h : effectiveModular) • (p.out • w) at he
  have hact : (q.out⁻¹ * (h : effectiveModular) * p.out) • w = v := by
    simp only [mul_smul]
    rw [← he, inv_smul_smul]
  have heff := effective_fdo_unique (q.out⁻¹ * (h : effectiveModular) * p.out) w hw
    (by rw [hact]; exact hv)
  have hrep : (h : effectiveModular) * p.out = q.out := by
    have ht := congrArg (fun a : effectiveModular => q.out * a) heff
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using ht
  have hpq : p = q := by
    calc
      p = congruenceClass p.out := (Quotient.out_eq p).symm
      _ = congruenceClass q.out := by
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        rw [← hrep, mul_inv_cancel_right]
        exact h.property
      _ = q := Quotient.out_eq q
  cases hpq
  have hh : (h : effectiveModular) = 1 := by
    exact mul_right_cancel (show (h : effectiveModular) * p.out = 1 * p.out by simpa using hrep)
  exact Subtype.ext hh

lemma congruenceDomain_ae_covers (N : ℕ) :
    ∀ᵐ z : UpperHalfPlane ∂volume, ∃ h : effectiveGamma0 N, h • z ∈ congruenceDomain N := by
  filter_upwards [effectiveModular_ae_covers] with z hz
  obtain ⟨g, hg⟩ := hz
  let q : CongruenceCoset N := congruenceClass g⁻¹
  have he : congruenceClass (N := N) g⁻¹ = congruenceClass q.out := (Quotient.out_eq q).symm
  have hmem : q.out * g ∈ effectiveGamma0 N := by
    have hr := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    simpa only [inv_inv] using hr
  let h : effectiveGamma0 N := ⟨q.out * g, hmem⟩
  refine ⟨h, mem_iUnion.mpr ⟨q, ?_⟩⟩
  exact ⟨g • z, hg, by simp only [h, Subgroup.mk_smul, mul_smul]⟩

/-- The actual congruence domain is a measurable fundamental domain of the effective `Γ₀(N)` action. -/
lemma isFundamentalDomain_congruenceDomain (N : ℕ) :
    IsFundamentalDomain (effectiveGamma0 N) (congruenceDomain N) volume := by
  apply IsFundamentalDomain.mk'' (isOpen_congruenceDomain N).measurableSet.nullMeasurableSet
    (congruenceDomain_ae_covers N)
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    exact hh (congruenceDomain_unique h w hw hz')
  · intro h
    exact (measurePreserving_smul h volume).quasiMeasurePreserving

end

end Erdos287.MaassPoincare
