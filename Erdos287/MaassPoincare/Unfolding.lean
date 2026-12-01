module

public import Erdos287.MaassPoincare.Continuity
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups Pointwise
open MeasureTheory

noncomputable section

/-- An actual congruence-group representative of a cusp coset. -/
def representative {N : ℕ} (q : CuspCoset N) : CongruenceSubgroup.Gamma0 N := q.out

lemma term_representative {N : ℕ} (n : ℤ) (φ : ℝ → ℂ)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    term n φ q z = seed n φ ((representative q).val • z) := by
  have he : mkCoset (representative q) = q := Quotient.out_eq q
  calc
    term n φ q z = term n φ (mkCoset (representative q)) z := congrArg (fun r => term n φ r z) he.symm
    _ = seed n φ ((representative q).val • z) := rfl

/-- Actual modular substitutions preserve `dx dy / y²`. -/
lemma modular_measurePreserving (g : SL(2, ℤ)) :
    MeasurePreserving (g • · : UpperHalfPlane → UpperHalfPlane) volume volume := by
  change MeasurePreserving
    (Matrix.SpecialLinearGroup.mapGL ℝ g • · : UpperHalfPlane → UpperHalfPlane) volume volume
  exact measurePreserving_smul _ _

lemma modular_measurableEmbedding (g : SL(2, ℤ)) :
    MeasurableEmbedding (g • · : UpperHalfPlane → UpperHalfPlane) := by
  change MeasurableEmbedding
    (Matrix.SpecialLinearGroup.mapGL ℝ g • · : UpperHalfPlane → UpperHalfPlane)
  exact measurableEmbedding_const_smul _

/-- One actual Poincaré summand unfolds to the corresponding translated integration region. -/
lemma integral_term_mul {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (q : CuspCoset N)
    (F : UpperHalfPlane → ℂ)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    (K : Set UpperHalfPlane) :
    (∫ z in K, term n φ q z * F z) =
      ∫ z in (representative q).val • K, seed n φ z * F z := by
  have hchange := (modular_measurePreserving (representative q).val).setIntegral_image_emb
    (modular_measurableEmbedding (representative q).val) (fun z => seed n φ z * F z) K
  rw [Set.image_smul] at hchange
  rw [hchange]
  congr 1
  funext z
  rw [term_representative, hF]

/-- Compact-region unfolding of the complete series, with the finite coset set supplied by its
actual support. Every term on the right uses the invariant hyperbolic area measure. -/
lemma exists_finset_integral_series_mul {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ s : Finset (CuspCoset N),
      (∫ z in K, series N n φ z * F z) =
        ∑ q ∈ s, ∫ z in (representative q).val • K, seed n φ z * F z := by
  obtain ⟨s, hs⟩ := exists_finset_series_on_compact hN n φ hb hcut hK
  refine ⟨s, ?_⟩
  calc
    (∫ z in K, series N n φ z * F z) =
        ∫ z in K, ∑ q ∈ s, term n φ q z * F z := by
      apply setIntegral_congr_fun hK.measurableSet
      intro z hz
      change series N n φ z * F z = ∑ q ∈ s, term n φ q z * F z
      rw [hs z hz, Finset.sum_mul]
    _ = ∑ q ∈ s, ∫ z in K, term n φ q z * F z := by
      apply integral_finsetSum
      intro q hq
      exact ((term_continuous n hφ q).mul hFc).continuousOn.integrableOn_compact hK
    _ = ∑ q ∈ s, ∫ z in (representative q).val • K, seed n φ z * F z := by
      apply Finset.sum_congr rfl
      intro q hq
      exact integral_term_mul n φ q F hF K

end

end Erdos287.MaassPoincare
