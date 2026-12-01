module

public import Erdos287.MaassPoincare.LaplacianSeries

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ContDiff Topology

lemma contDiff_iteratedDeriv_two {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (iteratedDeriv 2 φ) := by
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  have he : iteratedDeriv 2 φ = deriv (deriv φ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rwa [he]

lemma laplacianHeight_contDiff (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (laplacianHeight n φ) := by
  have hd := contDiff_iteratedDeriv_two hφ
  unfold laplacianHeight
  fun_prop

lemma iteratedDeriv_eq_zero_outside_height_interval (k : ℕ) (φ : ℝ → ℂ) {b B y : ℝ}
    (hcut : ∀ t, φ t ≠ 0 → b ≤ t ∧ t ≤ B) (hy : y < b ∨ B < y) :
    iteratedDeriv k φ y = 0 := by
  have he : φ =ᶠ[𝓝 y] (0 : ℝ → ℂ) := by
    rcases hy with hy | hy
    · filter_upwards [isOpen_Iio.mem_nhds hy] with t ht
      by_contra hn
      exact (not_le_of_gt ht) (hcut t hn).1
    · filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      by_contra hn
      exact (not_le_of_gt ht) (hcut t hn).2
  rw [he.iteratedDeriv_eq k]
  simp

/-- The concrete Laplacian height operator preserves the original compact positive-height support. -/
lemma laplacianHeight_support (n : ℤ) (φ : ℝ → ℂ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {y : ℝ}
    (hy : laplacianHeight n φ y ≠ 0) : b ≤ y ∧ y ≤ B := by
  have hzero (hout : y < b ∨ B < y) : laplacianHeight n φ y = 0 := by
    have hφ0 : φ y = 0 := by
      by_contra hn
      rcases hout with hout | hout
      · exact (not_le_of_gt hout) (hcut y hn).1
      · exact (not_le_of_gt hout) (hcut y hn).2
    have hd := iteratedDeriv_eq_zero_outside_height_interval 2 φ hcut hout
    simp only [laplacianHeight, hφ0, hd, smul_zero, sub_self]
  by_contra hn
  apply hy
  apply hzero
  rcases lt_or_ge y b with hby | hby
  · exact Or.inl hby
  · exact Or.inr (lt_of_not_ge (fun hyB => hn ⟨hby, hyB⟩))

/-- The explicit transformed seed already produces another true smooth `L²` Poincaré vector on the
same congruence surface, with exactly the original positive-height support. -/
noncomputable def laplacianSeedL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) : Lp ℂ 2 (quotientArea N) :=
  poincareL2 hN n (laplacianHeight_contDiff n hφ).continuous hb
    (fun _ hy => laplacianHeight_support n φ hcut hy)

end Erdos287.MaassPoincare
