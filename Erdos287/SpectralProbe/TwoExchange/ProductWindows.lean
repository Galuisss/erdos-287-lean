import Erdos287.SpectralProbe.TwoExchange.ProductMultiplicity
import Erdos287.SpectralProbe.SourceWindowMean

/-! Exact dyadic product-level transport for the original exceptional PVM mass. -/

namespace Erdos287.SpectralProbe.TwoExchange

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma mem_positiveSpectralWindow_real (C : ℝ) (l : ℕ+) :
    l ∈ positiveSpectralWindow C ↔ C < (l : ℝ) ∧ (l : ℝ) ≤ 2 * C := by
  rw [mem_positiveSpectralWindow, spectralLevelWindow, Finset.mem_filter, Finset.mem_Icc,
    Nat.le_floor_iff' l.pos.ne']
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨l.pos, h.2⟩, h.1⟩⟩

lemma product_spectral_windows_mem {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (p : ℕ+ × ℕ+) (hp : p ∈ positiveSpectralWindow U ×ˢ positiveSpectralWindow V) :
    p.1 * p.2 ∈ positiveSpectralWindow (U * V) ∪ positiveSpectralWindow (2 * (U * V)) := by
  obtain ⟨hpU, hpV⟩ := Finset.mem_product.mp hp
  obtain ⟨hulo, huhi⟩ := (mem_positiveSpectralWindow_real U p.1).mp hpU
  obtain ⟨hvlo, hvhi⟩ := (mem_positiveSpectralWindow_real V p.2).mp hpV
  have hu0 : (0 : ℝ) < p.1 := by exact_mod_cast p.1.pos
  have hv0 : (0 : ℝ) < p.2 := by exact_mod_cast p.2.pos
  have hlower : U * V < (p.1 : ℝ) * (p.2 : ℝ) :=
    (mul_lt_mul_of_pos_right hulo hV).trans (mul_lt_mul_of_pos_left hvlo hu0)
  have hupper : (p.1 : ℝ) * (p.2 : ℝ) ≤ 4 * (U * V) := by
    have hh := mul_le_mul huhi hvhi hv0.le (by positivity : 0 ≤ 2 * U)
    nlinarith
  have hcast : ((p.1 * p.2 : ℕ+) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by simp
  by_cases hmid : (p.1 : ℝ) * (p.2 : ℝ) ≤ 2 * (U * V)
  · exact Finset.mem_union_left _ ((mem_positiveSpectralWindow_real _ _).mpr (by simpa only [hcast] using ⟨hlower, hmid⟩))
  · apply Finset.mem_union_right
    apply (mem_positiveSpectralWindow_real _ _).mpr
    rw [hcast]
    exact ⟨lt_of_not_ge hmid, by linarith⟩

theorem product_exceptional_mass_le {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (T : ℝ) {Y : ℝ} (hY : 0 ≤ Y) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) {F : ℝ}
    (hdiv : ∀ l ∈ positiveSpectralWindow (U * V) ∪ positiveSpectralWindow (2 * (U * V)),
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ p ∈ positiveSpectralWindow U ×ˢ positiveSpectralWindow V,
      exceptionalSurfaceMass (p.1 * p.2).pos T Y I a hn0) ≤
        F * (exceptionalRealMean (U * V) T Y I a hn0 +
          exceptionalRealMean (2 * (U * V)) T Y I a hn0) := by
  classical
  let f : ℕ+ → ℝ := fun l => exceptionalSurfaceMass l.pos T Y I a hn0
  have hdisj : Disjoint (positiveSpectralWindow (U * V)) (positiveSpectralWindow (2 * (U * V))) := by
    apply Finset.disjoint_left.mpr
    intro l hl hr
    have hh := (mem_positiveSpectralWindow_real _ _).mp hl
    have hh' := (mem_positiveSpectralWindow_real _ _).mp hr
    exact (not_lt_of_ge hh.2) hh'.1
  have hmean (C : ℝ) : (∑ l ∈ positiveSpectralWindow C, f l) = exceptionalRealMean C T Y I a hn0 := by
    rw [sum_positiveSpectralWindow]
    rfl
  have hh := sum_product_levels_le (positiveSpectralWindow U) (positiveSpectralWindow V)
    (positiveSpectralWindow (U * V) ∪ positiveSpectralWindow (2 * (U * V))) f
    (product_spectral_windows_mem hU hV)
    (fun l hl => exceptionalSurfaceMass_nonneg l.pos T hY I a hn0) hdiv
  rw [Finset.sum_union hdisj, hmean, hmean] at hh
  exact hh

end
end Erdos287.SpectralProbe.TwoExchange
