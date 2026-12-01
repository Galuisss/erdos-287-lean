module

public import Erdos287.MaassPoincare.CuspTransport.NormalizedSeed

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped ContDiff

noncomputable section

def HasHeightCover (N : ℕ) (F : UpperHalfPlane → ℂ) : Prop :=
  ∃ a A : ℝ, 0 < a ∧ ∀ z, F z ≠ 0 → ∃ δ : CongruenceSubgroup.Gamma0 N,
    a ≤ (δ.val • z).im ∧ (δ.val • z).im ≤ A

/-- True compact support modulo the actual congruence action, expressed directly by positive
height images and the concrete normalizing matrix. -/
def heightCoverSubmodule {u v : ℕ} (w : Data u v) (hu : 0 < u) : Submodule ℂ (smoothL2Domain (u * v)) where
  carrier := {F | HasHeightCover (u * v) (fun z => F.val (w.element hu • z))}
  zero_mem' := by
    refine ⟨1, 1, zero_lt_one, ?_⟩
    intro z hz
    exact False.elim (hz rfl)
  add_mem' := by
    rintro F G ⟨a, A, ha, hF⟩ ⟨b, B, hb, hG⟩
    refine ⟨min a b, max A B, lt_min ha hb, ?_⟩
    intro z hz
    change F.val (w.element hu • z) + G.val (w.element hu • z) ≠ 0 at hz
    by_cases hFz : F.val (w.element hu • z) = 0
    · have hGz : G.val (w.element hu • z) ≠ 0 := by
        simpa only [hFz, zero_add] using hz
      obtain ⟨δ, hδ⟩ := hG z hGz
      exact ⟨δ, (min_le_right _ _).trans hδ.1, hδ.2.trans (le_max_right _ _)⟩
    · obtain ⟨δ, hδ⟩ := hF z hFz
      exact ⟨δ, (min_le_left _ _).trans hδ.1, hδ.2.trans (le_max_left _ _)⟩
  smul_mem' := by
    rintro c F ⟨a, A, ha, hF⟩
    refine ⟨a, A, ha, ?_⟩
    intro z hz
    change c • F.val (w.element hu • z) ≠ 0 at hz
    exact hF z (right_ne_zero_of_smul hz)

/-- The concrete graph-pair submodule whose first entry has the true compact height cover. -/
def heightCoverPairs {u v : ℕ} (w : Data u v) (hu : 0 < u) : Submodule ℂ
    (Lp ℂ 2 (quotientArea (u * v)) × Lp ℂ 2 (quotientArea (u * v))) where
  carrier := {p | ∃ F : smoothL2Domain (u * v), p.1 = smoothL2Embedding (u * v) F ∧
    F ∈ heightCoverSubmodule w hu}
  zero_mem' := ⟨0, (map_zero _).symm, (heightCoverSubmodule w hu).zero_mem⟩
  add_mem' := by
    rintro p q ⟨F, hF, hFc⟩ ⟨G, hG, hGc⟩
    exact ⟨F + G, by simp only [Prod.fst_add, map_add, hF, hG], (heightCoverSubmodule w hu).add_mem hFc hGc⟩
  smul_mem' := by
    rintro c p ⟨F, hF, hFc⟩
    exact ⟨c • F, by simp only [Prod.smul_fst, map_smul, hF],
      (heightCoverSubmodule w hu).smul_mem c hFc⟩

lemma poincareCoreGraph_le_heightCoverPairs {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v) :
    poincareCoreGraph (Nat.mul_pos hu hv) ≤ heightCoverPairs w hu := by
  apply Submodule.span_le.mpr
  rintro p ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
  refine ⟨poincareSmoothL2 (Nat.mul_pos hu hv) n hφ hb hcut, rfl, ?_⟩
  exact exists_transported_height_slab w hu n hb hcut

/-- Every function in the original actual form core has a fixed compact-positive-height cover
after the real normalizer action. -/
lemma coreSmooth_hasHeightCover {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)
    (x : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore) :
    HasHeightCover (u * v) (fun z => (FormJet.coreSmooth (Nat.mul_pos hu hv) x).val (w.element hu • z)) := by
  have hp : ((surfacePositiveCore (Nat.mul_pos hu hv)).coreInclusion x,
      (surfacePositiveCore (Nat.mul_pos hu hv)).coreOperator x) ∈ poincareCoreGraph (Nat.mul_pos hu hv) :=
    poincareCoreOperator_mem_graph (Nat.mul_pos hu hv) x
  obtain ⟨F, hF, hcover⟩ := poincareCoreGraph_le_heightCoverPairs w hu hv hp
  have he : F = FormJet.coreSmooth (Nat.mul_pos hu hv) x := by
    apply smoothL2Embedding_injective (u * v)
    exact hF.symm.trans (FormJet.coreSmooth_embedding (Nat.mul_pos hu hv) x).symm
  change HasHeightCover (u * v) (fun z => F.val (w.element hu • z)) at hcover
  simpa only [he] using hcover

lemma exists_denominator_of_heightCover {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hcover : HasHeightCover N F.val) :
    ∃ (χ : ℝ → ℝ) (a A : ℝ), ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y) ∧ 0 < a ∧
      (∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A) ∧
      ∀ z, F.val z ≠ 0 → 1 ≤ (series N 0 (fun y => (χ y : ℂ)) z).re := by
  obtain ⟨a, A, ha, hcover⟩ := hcover
  obtain ⟨χ, hχ, hχpos, hχcut, hχone⟩ := exists_real_height_cutoff (A := A) ha
  refine ⟨χ, a / 4, 2 * max A a, hχ, hχpos, by positivity, hχcut, ?_⟩
  intro z hz
  obtain ⟨δ, hδ⟩ := hcover z hz
  have hh := zeroMode_series_re_ge hN hχpos (by positivity : 0 < a / 4)
    (fun y hy => (hχcut y hy).1) (δ.val • z)
  rw [hχone _ hδ.1 hδ.2, series_invariant] at hh
  exact hh

end

end Erdos287.MaassPoincare.CuspTransport
