import Erdos287.ClassicalDI.IntervalMean.Basic
import Erdos287.DIAverage.CoprimeCarrier
import Erdos287.DIAverage.ClosedProductEnergy.Windows

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset DIAverage DIBilinear SpectralProbe

def positiveLevelWindowEmbedding (L : ℝ) : IntervalMean.levelWindow L ↪ ℕ+ where
  toFun n := ⟨n.val, IntervalMean.levelWindow_pos n.property⟩
  inj' := by
    intro a b h
    exact Subtype.ext (congrArg (fun n : ℕ+ => (n : ℕ)) h)

def positiveLevelWindow (L : ℝ) : Finset ℕ+ :=
  (IntervalMean.levelWindow L).attach.map (positiveLevelWindowEmbedding L)

theorem mem_positiveLevelWindow (L : ℝ) (l : ℕ+) :
    l ∈ positiveLevelWindow L ↔ (l : ℕ) ∈ IntervalMean.levelWindow L := by
  classical
  constructor
  · intro hl
    obtain ⟨v, hv, he⟩ := mem_map.mp hl
    have hh := congrArg (fun n : ℕ+ => (n : ℕ)) he
    change v.val = (l : ℕ) at hh
    exact hh ▸ v.property
  · intro hl
    apply mem_map.mpr
    exact ⟨⟨(l : ℕ), hl⟩, by simp, Subtype.ext rfl⟩

theorem mem_positiveLevelWindow_real (L : ℝ) (l : ℕ+) :
    l ∈ positiveLevelWindow L ↔ L ≤ (l : ℝ) ∧ (l : ℝ) < 2 * L := by
  rw [mem_positiveLevelWindow, IntervalMean.levelWindow, mem_filter, mem_Icc,
    Nat.le_floor_iff' l.pos.ne']
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨l.pos, h.2.le⟩, h⟩

theorem sum_positiveLevelWindow (L : ℝ) (f : ℕ+ → ℝ) :
    (∑ l ∈ positiveLevelWindow L, f l) =
      ∑ n : IntervalMean.levelWindow L,
        f ⟨n.val, IntervalMean.levelWindow_pos n.property⟩ := by
  classical
  rw [positiveLevelWindow, sum_map, Finset.univ_eq_attach]
  rfl

theorem positiveLevelWindow_double_disjoint {L : ℝ} :
    Disjoint (positiveLevelWindow L) (positiveLevelWindow (2 * L)) := by
  apply disjoint_left.mpr
  intro l hl hr
  have h₁ := (mem_positiveLevelWindow_real _ _).mp hl
  have h₂ := (mem_positiveLevelWindow_real _ _).mp hr
  linarith

theorem three_level_windows_sum (L : ℝ) (f : ℕ+ → ℝ) :
    (∑ l ∈ (positiveLevelWindow L ∪ positiveLevelWindow (2 * L)) ∪
      positiveLevelWindow (4 * L), f l) =
      (∑ l ∈ positiveLevelWindow L, f l) +
        (∑ l ∈ positiveLevelWindow (2 * L), f l) +
          ∑ l ∈ positiveLevelWindow (4 * L), f l := by
  have hdisj : Disjoint
      (positiveLevelWindow L ∪ positiveLevelWindow (2 * L))
      (positiveLevelWindow (4 * L)) := by
    apply disjoint_left.mpr
    intro l hl hr
    have hhi := (mem_positiveLevelWindow_real _ _).mp hr
    rcases mem_union.mp hl with hl | hl
    · have hlo := (mem_positiveLevelWindow_real _ _).mp hl
      have hL : 0 < L := by linarith [hlo.1, hlo.2]
      linarith
    · have hlo := (mem_positiveLevelWindow_real _ _).mp hl
      linarith
  rw [sum_union hdisj, sum_union positiveLevelWindow_double_disjoint]

/-- Three half-open level windows cover the closed product rectangle, including its upper atom. -/
theorem closedPair_three_windows_le {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (f : ℕ+ → ℝ) {F : ℝ} (hF : 0 ≤ F) (hf : ∀ l, 0 ≤ f l)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : dyadicPairWindow U V, f (closedPairLevel q)) ≤
      F * ((∑ l ∈ positiveLevelWindow (U * V), f l) +
        (∑ l ∈ positiveLevelWindow (2 * (U * V)), f l) +
          ∑ l ∈ positiveLevelWindow (4 * (U * V)), f l) := by
  classical
  let L := U * V
  let J := (positiveLevelWindow L ∪ positiveLevelWindow (2 * L)) ∪
    positiveLevelWindow (4 * L)
  have hL : 0 < L := mul_pos hU hV
  have hmap (q : dyadicPairWindow U V) : closedPairLevel q ∈ J := by
    have hb := closedPairLevel_bounds hU.le hV.le q
    by_cases hmid : (closedPairLevel q : ℝ) < 2 * L
    · exact mem_union_left _ (mem_union_left _
        ((mem_positiveLevelWindow_real _ _).mpr ⟨hb.1, hmid⟩))
    by_cases htop : (closedPairLevel q : ℝ) < 4 * L
    · exact mem_union_left _ (mem_union_right _
        ((mem_positiveLevelWindow_real _ _).mpr ⟨le_of_not_gt hmid, by linarith⟩))
    · exact mem_union_right _ ((mem_positiveLevelWindow_real _ _).mpr
        ⟨le_of_not_gt htop, by linarith [hb.2]⟩)
  let K := J ∩ closedProductLevelWindow L
  have hh := closedPair_sum_levels_le K f
    (fun q => mem_inter.mpr ⟨hmap q, closedPairLevel_mem_window hU.le hV.le q⟩)
    (fun l _ => hf l) (fun l hl => by
      have hb := closedProductLevelWindow_bounds hL.le l (mem_inter.mp hl).2
      exact hdiv l hb.1 hb.2)
  apply hh.trans
  have hsum : (∑ l ∈ K, f l) ≤ ∑ l ∈ J, f l :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun l _ _ => hf l)
  apply (mul_le_mul_of_nonneg_left hsum hF).trans_eq
  rw [show J = (positiveLevelWindow L ∪ positiveLevelWindow (2 * L)) ∪
    positiveLevelWindow (4 * L) from rfl, three_level_windows_sum]

theorem product_surfaceMass_le {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    {Y : ℝ} (hY : 0 ≤ Y) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) {F : ℝ} (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      IntervalMean.surfaceMass (closedPairLevel q.val).pos Y I a hn0) ≤
      F * (IntervalMean.mean (U * V) Y I a hn0 +
        IntervalMean.mean (2 * (U * V)) Y I a hn0 +
          IntervalMean.mean (4 * (U * V)) Y I a hn0) := by
  classical
  let f : ℕ+ → ℝ := fun l => IntervalMean.surfaceMass l.pos Y I a hn0
  have hnonneg : ∀ l, 0 ≤ f l := fun l => IntervalMean.surfaceMass_nonneg l.pos hY I a hn0
  have hsub : (∑ q : coprimeDyadicPairs U V, f (closedPairLevel q.val)) ≤
      ∑ q : dyadicPairWindow U V, f (closedPairLevel q) := by
    rw [sum_coe_sort (coprimeDyadicPairs U V)
      (fun q : dyadicPairWindow U V => f (closedPairLevel q))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun q _ _ => hnonneg (closedPairLevel q))
  apply (hsub.trans (closedPair_three_windows_le hU hV f hF hnonneg hdiv)).trans_eq
  simp_rw [sum_positiveLevelWindow]
  rfl

end

end Erdos287.ClassicalDI.CorrectedBound
