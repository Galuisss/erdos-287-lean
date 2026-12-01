module

public import Erdos287.MaassPoincare.Series
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.LocallyFinite

@[expose] public section

namespace Erdos287.MaassPoincare

open CuspMultiplicity Topology

/-- A neighborhood on which all bottom-row heights can be compared at once. -/
def heightNeighborhood (z : UpperHalfPlane) : Set UpperHalfPlane :=
  {w | |w.re - z.re| < z.im / 2 ∧ z.im / 2 < w.im ∧ w.im < 2 * z.im}

lemma heightNeighborhood_mem_nhds (z : UpperHalfPlane) : heightNeighborhood z ∈ 𝓝 z := by
  apply IsOpen.mem_nhds
  · unfold heightNeighborhood
    apply IsOpen.inter
    · exact isOpen_lt ((UpperHalfPlane.continuous_re.sub continuous_const).abs) continuous_const
    · exact (isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
        (isOpen_lt UpperHalfPlane.continuous_im continuous_const)
  · change |z.re - z.re| < z.im / 2 ∧ z.im / 2 < z.im ∧ z.im < 2 * z.im
    simpa using (show (0 : ℝ) < z.im / 2 ∧ z.im / 2 < z.im ∧ z.im < 2 * z.im by
      have := z.im_pos
      constructor <;> [linarith; constructor <;> linarith])

/-- The same positive height cutoff works throughout a neighborhood after a fixed factor 12. -/
lemma imageHeight_compare {z w : UpperHalfPlane} (hw : w ∈ heightNeighborhood z)
    {r : ℤ × ℤ} (hr : PositiveRow r) :
    imageHeight w.re w.im r / 12 ≤ imageHeight z.re z.im r := by
  let c : ℝ := r.1
  let d : ℝ := r.2
  let Dz := (c * z.re + d) ^ 2 + (c * z.im) ^ 2
  let Dw := (c * w.re + d) ^ 2 + (c * w.im) ^ 2
  have hDz : 0 < Dz := by
    have hh := imageHeight_pos z.re z.im_pos hr
    change 0 < z.im / Dz at hh
    exact (div_pos_iff.mp hh).resolve_right (by intro h; linarith [h.1, z.im_pos]) |>.2
  have hDw : 0 < Dw := by
    have hh := imageHeight_pos w.re w.im_pos hr
    change 0 < w.im / Dw at hh
    exact (div_pos_iff.mp hh).resolve_right (by intro h; linarith [h.1, w.im_pos]) |>.2
  rcases hw with ⟨hx, hy, hy'⟩
  have hx' : (z.re - w.re) ^ 2 ≤ w.im ^ 2 := by
    rcases abs_lt.mp hx with ⟨hx1, hx2⟩
    nlinarith [mul_nonneg (show 0 ≤ w.im - (z.re - w.re) by linarith)
      (show 0 ≤ w.im + (z.re - w.re) by linarith)]
  have hy2 : z.im ^ 2 ≤ 4 * w.im ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * w.im - z.im by linarith)
      (show 0 ≤ 2 * w.im + z.im by linarith [z.im_pos])]
  have hcx := mul_le_mul_of_nonneg_left hx' (sq_nonneg c)
  have hcy := mul_le_mul_of_nonneg_left hy2 (sq_nonneg c)
  have hA : (c * z.re + d) ^ 2 ≤
      2 * (c * w.re + d) ^ 2 + 2 * c ^ 2 * (z.re - w.re) ^ 2 := by
    nlinarith [sq_nonneg ((c * w.re + d) - c * (z.re - w.re))]
  have hD : Dz ≤ 6 * Dw := by dsimp [Dz, Dw]; nlinarith
  change (w.im / Dw) / 12 ≤ z.im / Dz
  rw [div_le_div_iff₀ (by positivity : 0 < (12 : ℝ)) hDz]
  rw [div_mul_eq_mul_div, div_le_iff₀ hDw]
  nlinarith [mul_le_mul_of_nonneg_left hD w.im_pos.le]

/-- The geometric height-cutoff family on the actual cusp cosets is locally finite. -/
lemma locallyFinite_height_ge {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 < b) :
    LocallyFinite (fun q : CuspCoset N => {z : UpperHalfPlane | b ≤ height q z}) := by
  intro z
  refine ⟨heightNeighborhood z, heightNeighborhood_mem_nhds z, ?_⟩
  apply (finite_height_ge hN z (show 0 < b / 12 by positivity)).subset
  intro q hq
  obtain ⟨w, hw, hwz⟩ := hq
  change b / 12 ≤ height q z
  have hh := imageHeight_compare hwz (row_properties q).2.1
  change height q w / 12 ≤ height q z at hh
  exact le_trans (div_le_div_of_nonneg_right hw (by norm_num)) hh

/-- Local finiteness of the actual nonzero summands for every seed with positive height cutoff. -/
lemma locallyFinite_term_support {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) :
    LocallyFinite (fun q : CuspCoset N => Function.support (term n φ q)) := by
  apply (locallyFinite_height_ge hN hb).subset
  intro q z hz
  induction q using Quotient.inductionOn with | h g =>
    change b ≤ height (mkCoset g) z
    rw [height_mk]
    apply hφ
    intro hzero
    apply hz
    change seed n φ (g.val • z) = 0
    simp only [seed, hzero, zero_mul]

end Erdos287.MaassPoincare
