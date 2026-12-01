/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.DoubleCoset
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

variable {G : Type*} [Group G]

noncomputable section

/-- Decomposition into a subgroup and inverse representatives of its left cosets. -/
def rightFactorEquiv (H : Subgroup G) : ((G ⧸ H) × H) ≃ G := by
  let f : ((G ⧸ H) × H) → G := fun p => (p.2 : G) * p.1.out⁻¹
  have hclass (p : (G ⧸ H) × H) :
      (QuotientGroup.mk (f p)⁻¹ : G ⧸ H) = p.1 := by
    dsimp [f]
    rw [mul_inv_rev, inv_inv]
    rw [QuotientGroup.mk_mul_of_mem _ (H.inv_mem p.2.property), QuotientGroup.out_eq']
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨q, h⟩ ⟨r, k⟩ he
    have hqr : q = r := (hclass (q, h)).symm.trans
      ((congrArg (fun g : G => (QuotientGroup.mk g⁻¹ : G ⧸ H)) he).trans (hclass (r, k)))
    subst r
    have hh : h = k := Subtype.ext (mul_right_cancel he)
    cases hh
    rfl
  · intro g
    let q : G ⧸ H := QuotientGroup.mk g⁻¹
    have hh : g * q.out ∈ H := by
      have hm : q.out⁻¹ * g⁻¹ ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q)
      simpa using H.inv_mem hm
    exact ⟨(q, ⟨g * q.out, hh⟩), by simp [f]⟩

@[simp] theorem rightFactorEquiv_apply (H : Subgroup G) (q : G ⧸ H) (h : H) :
    rightFactorEquiv H (q, h) = (h : G) * q.out⁻¹ := rfl

/-- Decomposition into left-coset representatives followed by a subgroup element. -/
def leftFactorEquiv (H : Subgroup G) : ((G ⧸ H) × H) ≃ G :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.inv H)).trans
    ((rightFactorEquiv H).trans (Equiv.inv G))

@[simp] theorem leftFactorEquiv_apply (H : Subgroup G) (q : G ⧸ H) (h : H) :
    leftFactorEquiv H (q, h) = q.out * (h : G) := by
  simp [leftFactorEquiv]

/-- An actual orbit sum splits into finitely many subgroup orbit sums. -/
theorem tsum_eq_sum_tsum (H : Subgroup G) [Fintype (G ⧸ H)]
    (F : G → ℂ) (hF : Summable F) :
    ∑' g, F g = ∑ q : G ⧸ H, ∑' h : H, F ((h : G) * q.out⁻¹) := by
  have hs : Summable (fun p : (G ⧸ H) × H => F (rightFactorEquiv H p)) :=
    hF.comp_injective (rightFactorEquiv H).injective
  calc
    ∑' g, F g = ∑' p : (G ⧸ H) × H, F (rightFactorEquiv H p) :=
      ((rightFactorEquiv H).tsum_eq F).symm
    _ = ∑' q : G ⧸ H, ∑' h : H, F ((h : G) * q.out⁻¹) := hs.tsum_prod
    _ = _ := tsum_fintype _

/-- Finite-index regrouping, with the representative acting on the seed. -/
theorem tsum_eq_sum_tsum_left (H : Subgroup G) [Fintype (G ⧸ H)]
    (F : G → ℂ) (hF : Summable F) :
    ∑' g, F g = ∑ q : G ⧸ H, ∑' h : H, F (q.out * (h : G)) := by
  have hs : Summable (fun p : (G ⧸ H) × H => F (leftFactorEquiv H p)) :=
    hF.comp_injective (leftFactorEquiv H).injective
  calc
    ∑' g, F g = ∑' p : (G ⧸ H) × H, F (leftFactorEquiv H p) :=
      ((leftFactorEquiv H).tsum_eq F).symm
    _ = ∑' q : G ⧸ H, ∑' h : H, F (q.out * (h : G)) := by
      simpa only [leftFactorEquiv_apply] using hs.tsum_prod
    _ = _ := tsum_fintype _

end

end Erdos287.TauCetiPort.Hecke
