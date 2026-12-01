import Erdos287.DIAverage.ClosedProductEnergy.Multiplicity
import Erdos287.SpectralProbe.TwoExchange.ProductWindows

/-! The exact two open-left level windows and the single closed-left endpoint. -/

namespace Erdos287.DIAverage

noncomputable section

open DIBilinear SpectralProbe SpectralProbe.TwoExchange

set_option backward.isDefEq.respectTransparency false

def closedLevelEndpoint (L : ℝ) : Finset ℕ+ :=
  (positiveLevelRange ⌊L⌋₊).filter (fun l => (l : ℝ) = L)

lemma mem_closedLevelEndpoint (L : ℝ) (l : ℕ+) :
    l ∈ closedLevelEndpoint L ↔ (l : ℝ) = L := by
  simp only [closedLevelEndpoint, Finset.mem_filter, mem_positiveLevelRange_floor]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

lemma closedLevelEndpoint_card (L : ℝ) : (closedLevelEndpoint L).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro l hl m hm
  have he : (l : ℝ) = (m : ℝ) := ((mem_closedLevelEndpoint L l).mp hl).trans
    ((mem_closedLevelEndpoint L m).mp hm).symm
  exact_mod_cast he

def closedProductLevelWindow (L : ℝ) : Finset ℕ+ :=
  (positiveSpectralWindow L ∪ positiveSpectralWindow (2 * L)) ∪ closedLevelEndpoint L

lemma closedProductLevelWindow_bounds {L : ℝ} (hL : 0 ≤ L) (l : ℕ+)
    (hl : l ∈ closedProductLevelWindow L) : L ≤ (l : ℝ) ∧ (l : ℝ) ≤ 4 * L := by
  rcases Finset.mem_union.mp hl with hwin | hend
  · rcases Finset.mem_union.mp hwin with hlo | hhi
    · have hh := (mem_positiveSpectralWindow_real L l).mp hlo
      exact ⟨hh.1.le, hh.2.trans (by linarith)⟩
    · have hh := (mem_positiveSpectralWindow_real (2 * L) l).mp hhi
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · have he := (mem_closedLevelEndpoint L l).mp hend
    rw [he]
    exact ⟨le_rfl, by linarith⟩

lemma closedPairLevel_mem_window {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (q : dyadicPairWindow U V) : closedPairLevel q ∈ closedProductLevelWindow (U * V) := by
  have hb := closedPairLevel_bounds hU hV q
  by_cases he : (closedPairLevel q : ℝ) = U * V
  · exact Finset.mem_union_right _ ((mem_closedLevelEndpoint _ _).mpr he)
  · have hlo : U * V < (closedPairLevel q : ℝ) := lt_of_le_of_ne hb.1 (Ne.symm he)
    apply Finset.mem_union_left
    by_cases hmid : (closedPairLevel q : ℝ) ≤ 2 * (U * V)
    · exact Finset.mem_union_left _ ((mem_positiveSpectralWindow_real _ _).mpr ⟨hlo, hmid⟩)
    · exact Finset.mem_union_right _ ((mem_positiveSpectralWindow_real _ _).mpr
        ⟨lt_of_not_ge hmid, by linarith [hb.2]⟩)

lemma closedProductLevelWindow_sum {L : ℝ} (hL : 0 ≤ L) (f : ℕ+ → ℝ) :
    (∑ l ∈ closedProductLevelWindow L, f l) =
      (∑ l ∈ positiveSpectralWindow L, f l) + (∑ l ∈ positiveSpectralWindow (2 * L), f l) +
        ∑ l ∈ closedLevelEndpoint L, f l := by
  have h12 : Disjoint (positiveSpectralWindow L) (positiveSpectralWindow (2 * L)) := by
    apply Finset.disjoint_left.mpr
    intro l hl hr
    have hh := (mem_positiveSpectralWindow_real _ _).mp hl
    have hh' := (mem_positiveSpectralWindow_real _ _).mp hr
    exact (not_lt_of_ge hh.2) hh'.1
  have he : Disjoint (positiveSpectralWindow L ∪ positiveSpectralWindow (2 * L)) (closedLevelEndpoint L) := by
    apply Finset.disjoint_left.mpr
    intro l hl hr
    have heq := (mem_closedLevelEndpoint L l).mp hr
    rcases Finset.mem_union.mp hl with hh | hh
    · have hh' := (mem_positiveSpectralWindow_real _ _).mp hh
      linarith [hh'.1]
    · have hh' := (mem_positiveSpectralWindow_real _ _).mp hh
      linarith [hh'.1]
  unfold closedProductLevelWindow
  rw [Finset.sum_union he, Finset.sum_union h12]

theorem closedPair_sum_windows_le {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (f : ℕ+ → ℝ) {F : ℝ} (hf : ∀ l, 0 ≤ f l)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : dyadicPairWindow U V, f (closedPairLevel q)) ≤
      F * ((∑ l ∈ positiveSpectralWindow (U * V), f l) +
        (∑ l ∈ positiveSpectralWindow (2 * (U * V)), f l) +
          ∑ l ∈ closedLevelEndpoint (U * V), f l) := by
  have hh := closedPair_sum_levels_le (closedProductLevelWindow (U * V)) f
    (closedPairLevel_mem_window hU hV) (fun l _ => hf l) (fun l hl => by
      have hb := closedProductLevelWindow_bounds (mul_nonneg hU hV) l hl
      exact hdiv l hb.1 hb.2)
  rw [closedProductLevelWindow_sum (mul_nonneg hU hV)] at hh
  exact hh

end
end Erdos287.DIAverage
