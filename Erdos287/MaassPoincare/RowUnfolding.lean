module

public import Erdos287.MaassPoincare.ReducedRows
public import Erdos287.MaassPoincare.FourierExpansion

@[expose] public section

namespace Erdos287.MaassPoincare

open CuspMultiplicity MeasureTheory

noncomputable section

/-- The actual matrix summand in a width-one Fourier coefficient. -/
def rowFourierKernel {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ) (r : PrimitiveRow N)
    {y : ℝ} (hy : 0 < y) (x : ℝ) : ℂ :=
  seed n φ ((matrixOfRow r).val • horocyclePoint x y hy) * phase (-m) x

lemma rowFourierKernel_continuous {N : ℕ} (n m : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (r : PrimitiveRow N) {y : ℝ} (hy : 0 < y) :
    Continuous (rowFourierKernel n m φ r hy) := by
  change Continuous (fun x => term n φ (mkCoset (matrixOfRow r)) (horocyclePoint x y hy) * phase (-m) x)
  exact ((term_continuous n hφ _).comp (horocyclePoint_continuous hy)).mul (phase_continuous _)

lemma matrixOfRow_im {N : ℕ} (r : PrimitiveRow N) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ((matrixOfRow r).val • horocyclePoint x y hy).im = imageHeight x y r.val := by
  rw [← imageHeight_modularBottomRow, matrixOfRow_bottomRow, horocyclePoint_re, horocyclePoint_im]

/-- A positive seed-height cutoff makes every nondiagonal real-line Fourier kernel compactly
supported; the displayed bound is uniform in the frequency parameters. -/
lemma rowFourierKernel_support_bound {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) {x : ℝ}
    (hx : rowFourierKernel n m φ r hy x ≠ 0) :
    |x| ≤ y / b + 1 + |(r.val.2 : ℝ)| := by
  let c : ℝ := r.val.1
  let d : ℝ := r.val.2
  have hc1 : 1 ≤ c := by dsimp [c]; exact_mod_cast hc
  have hcpos : 0 < c := by linarith
  have hφ : φ (imageHeight x y r.val) ≠ 0 := by
    intro hzero
    apply hx
    unfold rowFourierKernel seed
    rw [matrixOfRow_im, hzero, zero_mul, zero_mul]
  have hh := hcut _ hφ
  have hD : 0 < (c * x + d) ^ 2 + (c * y) ^ 2 := by
    have := sq_pos_of_pos (mul_pos hcpos hy)
    positivity
  change b ≤ y / ((c * x + d) ^ 2 + (c * y) ^ 2) at hh
  have hden := (le_div_iff₀ hD).1 hh
  have hsq : (c * x + d) ^ 2 ≤ y / b := by
    apply (le_div_iff₀ hb).2
    nlinarith [sq_nonneg (c * y)]
  have habs : |c * x + d| ≤ y / b + 1 := by
    nlinarith [sq_abs (c * x + d), sq_nonneg (|c * x + d| - 1), div_nonneg hy.le hb.le]
  have htri : |c * x| ≤ |c * x + d| + |d| := by
    calc
      |c * x| = |(c * x + d) - d| := by congr 1; ring
      _ ≤ |c * x + d| + |d| := abs_sub _ _
  rw [abs_mul, abs_of_pos hcpos] at htri
  have hcx : |x| ≤ c * |x| := by nlinarith [abs_nonneg x]
  exact le_trans hcx (htri.trans (by linarith))

lemma rowFourierKernel_hasCompactSupport {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    HasCompactSupport (rowFourierKernel n m φ r hy) := by
  apply HasCompactSupport.intro
    (K := Set.Icc (-(y / b + 1 + |(r.val.2 : ℝ)|)) (y / b + 1 + |(r.val.2 : ℝ)|)) isCompact_Icc
  intro x hx
  by_contra hne
  exact hx (abs_le.mp (rowFourierKernel_support_bound n m φ hb hcut r hc hy hne))

lemma rowFourierKernel_integrable {N : ℕ} (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    Integrable (rowFourierKernel n m φ r hy) :=
  (rowFourierKernel_continuous n m hφ r hy).integrable_of_hasCompactSupport
    (rowFourierKernel_hasCompactSupport n m φ hb hcut r hc hy)

lemma rowFourierKernel_shift {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ) (r : PrimitiveRow N)
    (k : ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    rowFourierKernel n m φ (shiftRow r k) hy x = rowFourierKernel n m φ r hy (x + k) := by
  unfold rowFourierKernel
  rw [seed_matrixOfRow_shift, horocyclePoint_add_int, phase_add_int]

/-- Genuine arithmetic unfolding of the `d = d₀ + ck` translates into the full real-line integral.
Continuity and the positive height cutoff close the convergence of this unfolding. -/
lemma hasSum_shifted_fourierCoefficient {N : ℕ} (n m : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    HasSum
      (fun k : ℤ => fourierCoefficient
        (fun z => seed n φ ((matrixOfRow (shiftRow r k)).val • z)) m hy)
      (∫ x : ℝ, rowFourierKernel n m φ r hy x) := by
  have hh := (rowFourierKernel_integrable n m hφ hb hcut r hc hy).hasSum_intervalIntegral_comp_add_int
  have he : (fun k : ℤ => ∫ x in (0 : ℝ)..1, rowFourierKernel n m φ r hy (x + k)) =
      fun k : ℤ => fourierCoefficient
        (fun z => seed n φ ((matrixOfRow (shiftRow r k)).val • z)) m hy := by
    funext k
    unfold fourierCoefficient
    congr 1
    funext x
    exact (rowFourierKernel_shift n m φ r k hy x).symm
  rwa [he] at hh

end

end Erdos287.MaassPoincare
