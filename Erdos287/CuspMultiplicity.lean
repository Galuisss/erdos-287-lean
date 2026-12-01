module

public import Erdos287.CuspMultiplicity.Packing
public import Erdos287.CuspMultiplicity.Primitive

@[expose] public section

namespace Erdos287.CuspMultiplicity

noncomputable section

/-- The area-preserving map from an integer bottom row at `x + iy` to the plane. -/
def bottomVector (x y : ℝ) (r : ℤ × ℤ) : ℂ :=
  ⟨((r.1 : ℝ) * x + r.2) / Real.sqrt y, (r.1 : ℝ) * Real.sqrt y⟩

/-- The height of a modular image with this bottom row. -/
def imageHeight (x y : ℝ) (r : ℤ × ℤ) : ℝ :=
  y / (((r.1 : ℝ) * x + r.2) ^ 2 + ((r.1 : ℝ) * y) ^ 2)

theorem bottomVector_det (x : ℝ) {y : ℝ} (hy : 0 < y) (p q : ℤ × ℤ) :
    (bottomVector x y p).re * (bottomVector x y q).im -
      (bottomVector x y p).im * (bottomVector x y q).re =
      ((p.2 * q.1 - p.1 * q.2 : ℤ) : ℝ) := by
  have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  simp only [bottomVector, Int.cast_sub, Int.cast_mul]
  field_simp
  ring

theorem bottomVector_norm_sq (x : ℝ) {y : ℝ} (hy : 0 < y) (r : ℤ × ℤ) :
    ‖bottomVector x y r‖ ^ 2 =
      (((r.1 : ℝ) * x + r.2) ^ 2 + ((r.1 : ℝ) * y) ^ 2) / y := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, bottomVector]
  have hs : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hs0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hs4 : Real.sqrt y ^ 4 = y ^ 2 := by
    calc
      Real.sqrt y ^ 4 = (Real.sqrt y ^ 2) ^ 2 := by ring
      _ = y ^ 2 := by rw [hs]
  field_simp
  rw [hs, hs4]
  ring

theorem imageHeight_pos (x : ℝ) {y : ℝ} (hy : 0 < y) {r : ℤ × ℤ}
    (hr : PositiveRow r) : 0 < imageHeight x y r := by
  have hd : 0 < ((r.1 : ℝ) * x + r.2) ^ 2 + ((r.1 : ℝ) * y) ^ 2 := by
    rcases hr with hc | ⟨hc, hd⟩
    · have hc' : (0 : ℝ) < r.1 := by exact_mod_cast hc
      have := sq_pos_of_pos (mul_pos hc' hy)
      positivity
    · have hd' : (0 : ℝ) < r.2 := by exact_mod_cast hd
      simp only [hc, Int.cast_zero, zero_mul, zero_add, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      positivity
  exact div_pos hy hd

/-- Height cutoff and the disk condition are the same condition. -/
theorem le_imageHeight_iff_norm_sq_le (x : ℝ) {y b : ℝ}
    (hy : 0 < y) (hb : 0 < b) {r : ℤ × ℤ} (hr : PositiveRow r) :
    b ≤ imageHeight x y r ↔ ‖bottomVector x y r‖ ^ 2 ≤ 1 / b := by
  have hheight := imageHeight_pos x hy hr
  rw [imageHeight] at hheight ⊢
  have hd : 0 < ((r.1 : ℝ) * x + r.2) ^ 2 + ((r.1 : ℝ) * y) ^ 2 :=
    (div_pos_iff.mp hheight).resolve_right (by intro h; linarith [h.1]) |>.2
  rw [bottomVector_norm_sq x hy, le_div_iff₀ hd, div_le_iff₀ hy,
    one_div_mul_eq_div, le_div_iff₀ hb]
  constructor <;> intro h <;> nlinarith

/-- Integer bottom rows of determinant-one matrices are primitive. -/
theorem isCoprime_bottomRow_of_det_one {a b c d : ℤ} (h : a * d - b * c = 1) :
    IsCoprime c d := ⟨-b, a, by nlinarith⟩

/-- The finite bottom-row count underlying the cusp-strip multiplicity estimate. -/
theorem card_primitive_bottomRows_norm_sq_le (s : Finset (ℤ × ℤ))
    (x : ℝ) {y b : ℝ} {l : ℕ} (hy : 0 < y) (hb : 0 < b) (hl : 0 < l)
    (hrows : ∀ r ∈ s, IsCoprime r.1 r.2 ∧ PositiveRow r ∧ (l : ℤ) ∣ r.1)
    (hnorm : ∀ r ∈ s, ‖bottomVector x y r‖ ^ 2 ≤ 1 / b) :
    (s.card : ℝ) ≤ 1 + Real.pi / ((l : ℝ) * b) := by
  apply card_le_of_det_separated s (bottomVector x y)
    (by exact_mod_cast hl) hb
  · intro r hr
    have hc : (0 : ℝ) ≤ r.1 := by exact_mod_cast (hrows r hr).2.1.first_nonneg
    exact mul_nonneg hc (Real.sqrt_nonneg _)
  · exact hnorm
  · intro p hp q hq hpq
    rw [bottomVector_det x hy]
    have hp' := hrows p hp
    have hq' := hrows q hq
    have hn : p.2 * q.1 - p.1 * q.2 ≠ 0 := by
      intro h
      apply hpq
      apply eq_of_primitive_det_eq_zero hp'.1 hq'.1 hp'.2.1 hq'.2.1
      linarith
    have hdiv : (l : ℤ) ∣ p.2 * q.1 - p.1 * q.2 :=
      dvd_sub (dvd_mul_of_dvd_right hq'.2.2 _) (dvd_mul_of_dvd_left hp'.2.2 _)
    have h := le_abs_of_dvd (by exact_mod_cast hl) hn hdiv
    exact_mod_cast h

/-- A width-one cusp strip above height `b` has at most `1 + π/(lb)` representatives. -/
theorem card_primitive_bottomRows_height_ge (s : Finset (ℤ × ℤ))
    (x : ℝ) {y b : ℝ} {l : ℕ} (hy : 0 < y) (hb : 0 < b) (hl : 0 < l)
    (hrows : ∀ r ∈ s, IsCoprime r.1 r.2 ∧ PositiveRow r ∧ (l : ℤ) ∣ r.1)
    (hheight : ∀ r ∈ s, b ≤ imageHeight x y r) :
    (s.card : ℝ) ≤ 1 + Real.pi / ((l : ℝ) * b) := by
  apply card_primitive_bottomRows_norm_sq_le s x hy hb hl hrows
  intro r hr
  exact (le_imageHeight_iff_norm_sq_le x hy hb (hrows r hr).2.1).mp (hheight r hr)

/-- All positive primitive representatives satisfying the level and height conditions. -/
def primitiveBottomRows (x y b : ℝ) (l : ℕ) : Set (ℤ × ℤ) :=
  {r | IsCoprime r.1 r.2 ∧ PositiveRow r ∧ (l : ℤ) ∣ r.1 ∧ b ≤ imageHeight x y r}

theorem finite_primitiveBottomRows (x : ℝ) {y b : ℝ} {l : ℕ}
    (hy : 0 < y) (hb : 0 < b) (hl : 0 < l) :
    (primitiveBottomRows x y b l).Finite := by
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + Real.pi / ((l : ℝ) * b))
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h n
  have hc := card_primitive_bottomRows_height_ge s x hy hb hl
    (fun r hr => ⟨(hs hr).1, (hs hr).2.1, (hs hr).2.2.1⟩)
    (fun r hr => (hs hr).2.2.2)
  rw [hcard] at hc
  exact (not_lt_of_ge hc) hn

/-- The actual set of bottom-row representatives satisfies the multiplicity bound. -/
theorem ncard_primitiveBottomRows_le (x : ℝ) {y b : ℝ} {l : ℕ}
    (hy : 0 < y) (hb : 0 < b) (hl : 0 < l) :
    ((primitiveBottomRows x y b l).ncard : ℝ) ≤ 1 + Real.pi / ((l : ℝ) * b) := by
  classical
  let hs := finite_primitiveBottomRows x hy hb hl
  have hc := card_primitive_bottomRows_height_ge hs.toFinset x hy hb hl
    (fun r hr => ⟨(hs.mem_toFinset.mp hr).1, (hs.mem_toFinset.mp hr).2.1,
      (hs.mem_toFinset.mp hr).2.2.1⟩)
    (fun r hr => (hs.mem_toFinset.mp hr).2.2.2)
  simpa only [Set.ncard_eq_toFinset_card _ hs] using hc

end

end Erdos287.CuspMultiplicity
