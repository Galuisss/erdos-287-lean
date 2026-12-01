module

public import Erdos287.PoincareBound.Synthesis

/-! The synthesis estimate as a norm bound on the actual quotient Hilbert space. -/

@[expose] public section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped ENNReal InnerProductSpace
open scoped Classical

def surfaceCombination (N : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (u : CongruenceSurface N) : ℂ := ∑ n ∈ I, a n * seriesOnSurface N n (φ n) u

theorem memLp_surfaceCombination {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    MemLp (surfaceCombination N I a φ) 2 (quotientArea N) :=
  memLp_finsetSum I (fun n hn =>
    (memLp_seriesOnSurface hN n (hφ n hn) hb (hcut n hn)).const_mul (a n))

def combinationL2 {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Lp ℂ 2 (quotientArea N) :=
  (memLp_surfaceCombination hN I a φ hφ hb hcut).toLp (surfaceCombination N I a φ)

theorem l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  apply integral_congr_ae
  filter_upwards [] with x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

theorem combinationL2_norm_sq_eq {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖combinationL2 hN I a φ hφ hb hcut‖ ^ 2 =
      ∫ z in congruenceDomain N, ‖seriesCombination N I a φ z‖ ^ 2 := by
  have hm : Measurable (surfaceCombination N I a φ) :=
    Finset.measurable_fun_sum I (fun n hn => measurable_const.mul
      (measurable_seriesOnSurface hN n (hφ n hn) hb (fun y hy => (hcut n hn y hy).1)))
  rw [l2_norm_sq_eq_integral]
  calc
    _ = ∫ u : CongruenceSurface N, ‖surfaceCombination N I a φ u‖ ^ 2 ∂quotientArea N := by
      apply integral_congr_ae
      filter_upwards [(memLp_surfaceCombination hN I a φ hφ hb hcut).coeFn_toLp] with u hu
      change (combinationL2 hN I a φ hφ hb hcut) u = surfaceCombination N I a φ u at hu
      rw [hu]
    _ = _ := by
      have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
      rw [quotientArea, integral_map hπ.aemeasurable
        (hm.norm.pow_const 2).aestronglyMeasurable]
      rfl

theorem combinationL2_synthesis_bound {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖combinationL2 hN I a φ hφ hb hcut‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖φ n y‖ ^ 2) := by
  rw [combinationL2_norm_sq_eq]
  exact seriesCombination_synthesis_bound hN I a φ hφ hb hcut

end

end Erdos287.PoincareBound
