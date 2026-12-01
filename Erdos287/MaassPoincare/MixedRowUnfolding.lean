module

public import Erdos287.MaassPoincare.MixedRowDecomposition
public import Erdos287.MaassPoincare.ExplicitKernel

/-! Actual real-line Fourier unfolding of the integer translates of a mixed cusp row. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer CuspMultiplicity MeasureTheory Set
open scoped MatrixGroups

lemma geometricFourierKernel_continuous (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Continuous (geometricFourierKernel n m φ c hc hy) := by
  unfold geometricFourierKernel
  exact (((seed_continuous n hφ).comp (continuous_const_smul (scaledInversion c hc))).comp
    (horocyclePoint_continuous hy)).mul (phase_continuous _)

lemma geometricFourierKernel_hasCompactSupport (n m : ℤ) (φ : ℝ → ℂ) {b : ℝ}
    (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    HasCompactSupport (geometricFourierKernel n m φ c hc hy) := by
  let L := y / (b * c ^ 2)
  have hL : 0 ≤ L := (div_pos hy (mul_pos hb (sq_pos_of_ne_zero hc))).le
  apply HasCompactSupport.intro (K := Icc (-(L + 1)) (L + 1)) isCompact_Icc
  intro t ht
  by_contra hn
  have hφ : φ (y / (c ^ 2 * (t ^ 2 + y ^ 2))) ≠ 0 := by
    intro hz
    apply hn
    rw [geometricFourierKernel_explicit, hz, zero_mul, zero_mul]
  have hh := hcut _ hφ
  have hD : 0 < c ^ 2 * (t ^ 2 + y ^ 2) :=
    mul_pos (sq_pos_of_ne_zero hc) (by nlinarith [sq_nonneg t, sq_pos_of_pos hy])
  have hden := (le_div_iff₀ hD).mp hh
  have hsq : t ^ 2 ≤ L := by
    apply (le_div_iff₀ (mul_pos hb (sq_pos_of_ne_zero hc))).mpr
    nlinarith [mul_nonneg (mul_nonneg hb.le (sq_nonneg c)) (sq_nonneg y)]
  have habs : |t| ≤ L + 1 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  exact ht (abs_le.mp habs)

lemma integrable_geometricFourierKernel (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ}
    (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) (c : ℝ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Integrable (geometricFourierKernel n m φ c hc hy) :=
  (geometricFourierKernel_continuous n m hφ c hc hy).integrable_of_hasCompactSupport
    (geometricFourierKernel_hasCompactSupport n m φ hb hcut c hc hy)

lemma integrable_mixed_seed_fourier {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ}
    (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => seed n φ (r.element hu • horocyclePoint x y hy) * phase (-m) x) := by
  simp_rw [mixed_seed_fourier_factorization r hu hq n m φ hy]
  exact ((integrable_geometricFourierKernel n m hφ hb hcut _ _ hy).comp_add_right _).const_mul _

lemma mixed_rightShift_element {u v : ℕ} (r : Data u v) (hu : 0 < u) (k : ℤ) :
    (r.rightShift k).element hu = r.element hu * realTranslation (k : ℝ) := by
  apply Subtype.ext
  change (r.rightShift k).matrix = r.matrix * !![1, (k : ℝ); 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Data.element, Data.matrix, Data.integralMatrix, Data.rightShift, realTranslation,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring

lemma seed_rightShift {u v : ℕ} (r : Data u v) (hu : 0 < u) (n : ℤ) (φ : ℝ → ℂ)
    (k : ℤ) (z : UpperHalfPlane) :
    seed n φ ((r.rightShift k).element hu • z) = seed n φ (r.element hu • ((k : ℝ) +ᵥ z)) := by
  rw [mixed_rightShift_element, mul_smul, realTranslation_smul]

lemma seed_eq_of_mixedRows {u v : ℕ} (w r s : Data u v) (hu : 0 < u) (hv : 0 < v)
    (he : positiveRepresentative (r.c, r.d) = positiveRepresentative (s.c, s.d))
    (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ (r.element hu • z) = seed n φ (s.element hu • z) := by
  have hcoset := (relativeElement_cosetRow_iff w r s hu hv).mpr he
  have hh := seed_eq_of_cosetRow_eq n φ hcoset (w.element hu • z)
  rw [← CuspNormalizer.realEmbedding_smul, ← mul_smul, Data.realEmbedding_relativeElement_mul,
    ← CuspNormalizer.realEmbedding_smul, ← mul_smul, Data.realEmbedding_relativeElement_mul] at hh
  exact hh

lemma hasSum_mixed_shifted_fourier {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ}
    (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => fourierCoefficient (fun z => seed n φ ((r.rightShift k).element hu • z)) m hy)
      ((phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy t) := by
  have hh := (integrable_mixed_seed_fourier r hu hq n m hφ hb hcut hy).hasSum_intervalIntegral_comp_add_int
  have he : (fun k : ℤ => ∫ x in (0 : ℝ)..1,
      seed n φ (r.element hu • horocyclePoint (x + k) y hy) * phase (-m) (x + k)) =
      fun k : ℤ => fourierCoefficient (fun z => seed n φ ((r.rightShift k).element hu • z)) m hy := by
    funext k
    unfold fourierCoefficient
    congr 1
    funext x
    dsimp only
    rw [seed_rightShift, ← horocyclePoint_add_int, phase_add_int]
  rw [he, integral_mixed_seed_fourier r hu hq n m φ hy] at hh
  exact hh

end
end Erdos287.MaassPoincare
