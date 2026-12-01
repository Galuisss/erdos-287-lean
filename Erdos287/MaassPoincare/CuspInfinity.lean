module

public import Erdos287.MaassPoincare.Series

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity

/-- The unique cusp coset with lower-left entry zero. -/
def identityCoset (N : ℕ) : CuspCoset N := mkCoset 1

@[simp] lemma row_identityCoset (N : ℕ) : row (identityCoset N) = (0, 1) := by
  simp only [identityCoset, row_mk, cosetRow, positiveRepresentative]
  norm_num [modularBottomRow, PositiveRow]

lemma eq_identityCoset_iff {N : ℕ} (q : CuspCoset N) :
    q = identityCoset N ↔ (row q).1 = 0 := by
  constructor
  · intro he
    rw [he, row_identityCoset]
  · intro hc
    apply row_injective
    rw [row_identityCoset]
    apply Prod.ext hc
    have hp := (row_properties q).1
    have hpos := (row_properties q).2.1
    rw [hc] at hp
    obtain ⟨a, d, hd⟩ := hp
    have hu : IsUnit (row q).2 := IsUnit.of_mul_eq_one d (by simpa [mul_comm] using hd)
    have habs := Int.isUnit_iff_abs_eq.mp hu
    have hdpos : 0 < (row q).2 := by
      rcases hpos with hpos | ⟨_, hpos⟩
      · omega
      · exact hpos
    simpa [abs_of_pos hdpos] using habs

/-- A nonidentity cusp coset has an actual lower-left entry of absolute size at least the level. -/
lemma level_le_row_first {N : ℕ} (hN : 0 < N) {q : CuspCoset N}
    (hq : q ≠ identityCoset N) : (N : ℤ) ≤ (row q).1 := by
  have hcne : (row q).1 ≠ 0 := fun hc => hq ((eq_identityCoset_iff q).2 hc)
  have hcpos : 0 < (row q).1 := by
    have := (row_properties q).2.1.first_nonneg
    omega
  simpa only [abs_of_pos hcpos] using
    le_abs_of_dvd (by exact_mod_cast hN) hcne (row_properties q).2.2

/-- The exact height bound for every nondiagonal Poincaré summand. -/
lemma height_le_of_ne_identity {N : ℕ} (hN : 0 < N) {q : CuspCoset N}
    (hq : q ≠ identityCoset N) (z : UpperHalfPlane) :
    height q z ≤ 1 / ((N : ℝ) ^ 2 * z.im) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (N : ℝ) ≤ (row q).1 := by exact_mod_cast level_le_row_first hN hq
  have hc2 : (N : ℝ) ^ 2 ≤ ((row q).1 : ℝ) ^ 2 := by nlinarith
  have hden : 0 < (((row q).1 : ℝ) * z.re + (row q).2) ^ 2 +
      (((row q).1 : ℝ) * z.im) ^ 2 := by
    have hh := imageHeight_pos z.re z.im_pos (row_properties q).2.1
    unfold imageHeight at hh
    exact (div_pos_iff.mp hh).resolve_right (by intro h; linarith [h.1, z.im_pos]) |>.2
  unfold height imageHeight
  apply (div_le_div_iff₀ hden (by positivity : 0 < (N : ℝ) ^ 2 * z.im)).2
  nlinarith [mul_le_mul_of_nonneg_right hc2 (sq_nonneg z.im),
    sq_nonneg (((row q).1 : ℝ) * z.re + (row q).2)]

/-- Above the support-dependent cusp height the entire series is exactly its identity summand. -/
lemma series_eq_seed_of_high {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (_hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y)
    (z : UpperHalfPlane) (hz : 1 < b * ((N : ℝ) ^ 2 * z.im)) :
    series N n φ z = seed n φ z := by
  classical
  have hterm : ∀ q : CuspCoset N, q ≠ identityCoset N → term n φ q z = 0 := by
    intro q hq
    by_contra hne
    have hh : b ≤ height q z := by
      induction q using Quotient.inductionOn with | h g =>
        change b ≤ height (mkCoset g) z
        rw [height_mk]
        apply hφ
        intro hzero
        apply hne
        change seed n φ (g.val • z) = 0
        simp only [seed, hzero, zero_mul]
    have hbound := hh.trans (height_le_of_ne_identity hN hq z)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h := (le_div_iff₀ (by positivity : 0 < (N : ℝ) ^ 2 * z.im)).1 hbound
    linarith
  unfold series
  rw [tsum_eq_single (identityCoset N) hterm]
  change seed n φ ((1 : SL(2, ℤ)) • z) = seed n φ z
  rw [one_smul]

/-- A compact height seed gives an actual zero cusp tail. -/
lemma series_eq_zero_of_high {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b B : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (z : UpperHalfPlane) (hz : 1 < b * ((N : ℝ) ^ 2 * z.im)) (hB : B < z.im) :
    series N n φ z = 0 := by
  rw [series_eq_seed_of_high hN n φ hb (fun y hy => (hφ y hy).1) z hz]
  have hzero : φ z.im = 0 := by by_contra h; exact (not_le_of_gt hB) (hφ z.im h).2
  simp only [seed, hzero, zero_mul]

end Erdos287.MaassPoincare
