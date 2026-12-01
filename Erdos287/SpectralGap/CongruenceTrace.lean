module

public import Erdos287.MaassPoincare.CongruenceDomain

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise ENNReal

noncomputable section

/-- Right translation on the actual finite left-coset set of the congruence group. -/
def congruenceCosetRightMul (N : ℕ) (g : effectiveModular) : CongruenceCoset N ≃ CongruenceCoset N where
  toFun := Quotient.map (fun a => a * g) (fun a b hab => by
    apply QuotientGroup.rightRel_apply.mpr
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using QuotientGroup.rightRel_apply.mp hab)
  invFun := Quotient.map (fun a => a * g⁻¹) (fun a b hab => by
    apply QuotientGroup.rightRel_apply.mpr
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using QuotientGroup.rightRel_apply.mp hab)
  left_inv q := by
    induction q using Quotient.inductionOn with | h a =>
      change congruenceClass (a * g * g⁻¹) = congruenceClass a
      rw [mul_inv_cancel_right]
  right_inv q := by
    induction q using Quotient.inductionOn with | h a =>
      change congruenceClass (a * g⁻¹ * g) = congruenceClass a
      rw [inv_mul_cancel_right]

lemma invariant_value_of_congruenceClass_eq {N : ℕ} {F : UpperHalfPlane → ℝ≥0∞}
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    {a b : effectiveModular} (he : congruenceClass (N := N) a = congruenceClass b) (z : UpperHalfPlane) :
    F (a • z) = F (b • z) := by
  have hm : b * a⁻¹ ∈ effectiveGamma0 N := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  have hh := hinv ⟨b * a⁻¹, hm⟩ (a • z)
  simpa only [Subgroup.mk_smul, mul_smul, inv_smul_smul] using hh.symm

/-- The true nonnegative density trace from `Γ₀(N)` to the full modular surface. -/
def congruenceTrace (N : ℕ) (F : UpperHalfPlane → ℝ≥0∞) (z : UpperHalfPlane) : ℝ≥0∞ :=
  ∑' q : CongruenceCoset N, F (q.out • z)

theorem congruenceTrace_invariant {N : ℕ} (F : UpperHalfPlane → ℝ≥0∞)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (g : effectiveModular) (z : UpperHalfPlane) : congruenceTrace N F (g • z) = congruenceTrace N F z := by
  have hterm (q : CongruenceCoset N) :
      F (q.out • (g • z)) = F ((congruenceCosetRightMul N g q).out • z) := by
    rw [← mul_smul]
    apply invariant_value_of_congruenceClass_eq hinv
    calc
      congruenceClass (q.out * g) = congruenceCosetRightMul N g (congruenceClass q.out) := rfl
      _ = congruenceCosetRightMul N g q := congrArg _ (Quotient.out_eq q)
      _ = congruenceClass (congruenceCosetRightMul N g q).out := (Quotient.out_eq _).symm
  unfold congruenceTrace
  simp_rw [hterm]
  exact (congruenceCosetRightMul N g).tsum_eq (fun q => F (q.out • z))

theorem congruenceTrace_measurable {N : ℕ} {F : UpperHalfPlane → ℝ≥0∞} (hF : Measurable F) :
    Measurable (congruenceTrace N F) :=
  Measurable.ennreal_tsum (fun q => hF.comp (measurable_const_smul q.out))

lemma congruenceDomain_cells_pairwise (N : ℕ) :
    Pairwise (fun p q : CongruenceCoset N => Disjoint (p.out • ModularGroup.fdo) (q.out • ModularGroup.fdo)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  change q.out • y = p.out • x at he
  have hact : (q.out⁻¹ * p.out) • x = y := by
    rw [mul_smul, ← he, inv_smul_smul]
  have hg := effective_fdo_unique (q.out⁻¹ * p.out) x hx (by rw [hact]; exact hy)
  have hpqout : p.out = q.out := by
    have hh := congrArg (q.out * ·) hg
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using hh
  apply hpq
  calc
    p = congruenceClass p.out := (Quotient.out_eq p).symm
    _ = congruenceClass q.out := congrArg congruenceClass hpqout
    _ = q := Quotient.out_eq q

/-- Exact mass transfer: summing the genuine congruence-coset densities over one modular cell
recovers the original congruence fundamental-domain integral. -/
theorem lintegral_congruenceTrace {N : ℕ} (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in ModularGroup.fdo, congruenceTrace N F z) =
      ∫⁻ z in congruenceDomain N, F z := by
  unfold congruenceTrace
  have hm (q : CongruenceCoset N) : AEMeasurable (fun z : UpperHalfPlane => F (q.out • z))
      (volume.restrict ModularGroup.fdo) := (hF.comp (measurable_const_smul q.out)).aemeasurable
  rw [lintegral_tsum hm]
  calc
    _ = ∑' q : CongruenceCoset N, ∫⁻ z in q.out • ModularGroup.fdo, F z := by
      apply tsum_congr
      intro q
      have hh := (effective_measurePreserving q.out).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) F ModularGroup.fdo
      rwa [Set.image_smul] at hh
    _ = _ := (lintegral_iUnion (fun q : CongruenceCoset N => (ModularGroup.isOpen_fdo.smul q.out).measurableSet)
      (congruenceDomain_cells_pairwise N) F).symm

end

end Erdos287.SpectralGap
