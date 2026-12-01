module

public import Erdos287.MaassPoincare.Cosets
public import Mathlib.GroupTheory.Coset.Basic

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

/-- The actual parabolic cusp-infinity stabilizer in `Γ₀(N)`, including the central sign. -/
def infinitySubgroup (N : ℕ) : Subgroup (CongruenceSubgroup.Gamma0 N) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by norm_num
  mul_mem' {g h} hg hh := by
    change g.val 1 0 = 0 at hg
    change h.val 1 0 = 0 at hh
    change (g.val * h.val) 1 0 = 0
    rw [coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg, hh, mul_zero, zero_mul, zero_add]
  inv_mem' {g} hg := by
    change g.val⁻¹ 1 0 = 0
    simp only [SL2_inv_expl, cons_val_one, cons_val_zero, neg_eq_zero]
    exact hg

/-- The signed primitive-row relation is exactly the genuine parabolic left-coset relation. -/
lemma cuspSetoid_iff_parabolic {N : ℕ} (g h : CongruenceSubgroup.Gamma0 N) :
    cuspSetoid N g h ↔ h * g⁻¹ ∈ infinitySubgroup N := by
  change cosetRow g.val = cosetRow h.val ↔ (h.val * g.val⁻¹) 1 0 = 0
  rw [cosetRow_eq_iff]
  have hm := (Matrix.two_mul_expl h.val.val (g.val⁻¹).val).2.2.1
  change _ ↔ (h.val.val * (g.val⁻¹).val) 1 0 = 0
  rw [hm]
  simp only [SL2_inv_expl, cons_val_zero, cons_val_one, mul_neg]
  constructor <;> intro he <;> nlinarith

/-- Identification with the standard group-theoretic space `Γ∞ \ Γ₀(N)`. -/
def parabolicCosetEquiv (N : ℕ) :
    CuspCoset N ≃ Quotient (QuotientGroup.rightRel (infinitySubgroup N)) :=
  Quotient.congrRight (fun g h => (cuspSetoid_iff_parabolic g h).trans
    QuotientGroup.rightRel_apply.symm)

end Erdos287.MaassPoincare
