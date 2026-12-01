module

public import Erdos287.MaassPoincare.RowUnfolding
public import Erdos287.CuspNormalizer.Geometry
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup MeasureTheory

noncomputable section

/-- Real translation as an actual determinant-one matrix. -/
def realTranslation (t : ℝ) : SL(2, ℝ) :=
  ⟨!![1, t; 0, 1], by simp⟩

/-- The actual determinant-one inversion giving the geometric Fourier kernel at modulus `c`. -/
def scaledInversion (c : ℝ) (hc : c ≠ 0) : SL(2, ℝ) :=
  ⟨!![0, -c⁻¹; c, 0], by simp [Matrix.det_fin_two_of, hc]⟩

lemma realTranslation_smul (t : ℝ) (z : UpperHalfPlane) :
    realTranslation t • z = t +ᵥ z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd]
  simp [realTranslation, add_comm]

/-- Exact Bruhat factorization of the real image of every nondiagonal modular matrix. -/
lemma realEmbedding_factorization (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) :
    CuspNormalizer.realEmbedding g =
      realTranslation ((g 0 0 : ℝ) / (g 1 0 : ℝ)) *
        scaledInversion (g 1 0 : ℝ) (by exact_mod_cast hc) *
          realTranslation ((g 1 1 : ℝ) / (g 1 0 : ℝ)) := by
  have hc' : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hdet : (g 0 0 : ℝ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by
    exact_mod_cast hdetZ
  apply Subtype.ext
  change g.val.map (Int.castRingHom ℝ) =
    ((!![1, (g 0 0 : ℝ) / (g 1 0 : ℝ); 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![0, -((g 1 0 : ℝ))⁻¹; (g 1 0 : ℝ), 0]) *
      !![1, (g 1 1 : ℝ) / (g 1 0 : ℝ); 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc']
  all_goals field_simp [hc']
  all_goals linear_combination -hdet

lemma horocyclePoint_add (s x y : ℝ) (hy : 0 < y) :
    horocyclePoint (x + s) y hy = s +ᵥ horocyclePoint x y hy := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [horocyclePoint, UpperHalfPlane.coe_vadd, add_comm]

lemma phase_add (n : ℤ) (x s : ℝ) : phase n (x + s) = phase n x * phase n s := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_neg_mul (n : ℤ) (x : ℝ) : phase (-n) x * phase n x = 1 := by
  rw [phase_mul]
  simp [phase]

lemma seed_realTranslate (n : ℤ) (φ : ℝ → ℂ) (s : ℝ) (z : UpperHalfPlane) :
    seed n φ (s +ᵥ z) = phase n s * seed n φ z := by
  unfold seed
  rw [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re]
  change φ z.im * phase n (s + z.re) = phase n s * (φ z.im * phase n z.re)
  rw [phase_add]
  ring

/-- The universal actual geometric Fourier kernel at modulus `c`. -/
def geometricFourierKernel (n m : ℤ) (φ : ℝ → ℂ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) : ℂ :=
  seed n φ (scaledInversion c hc • horocyclePoint t y hy) * phase (-m) t

lemma rowFourierKernel_eq_geometric {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    rowFourierKernel n m φ r hy x =
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ))) *
        geometricFourierKernel n m φ (r.val.1 : ℝ) (by exact_mod_cast hc.ne') hy
          (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) := by
  let g := (matrixOfRow r).val
  have hrow := matrixOfRow_bottomRow r
  have hgc : g 1 0 = r.val.1 := congrArg Prod.fst hrow
  have hgd : g 1 1 = r.val.2 := congrArg Prod.snd hrow
  have hc' : g 1 0 ≠ 0 := by rw [hgc]; exact hc.ne'
  unfold rowFourierKernel geometricFourierKernel
  rw [← CuspNormalizer.realEmbedding_smul, realEmbedding_factorization g hc', mul_smul,
    mul_smul, realTranslation_smul, realTranslation_smul, seed_realTranslate]
  simp only [hgc, hgd]
  rw [← horocyclePoint_add, phase_add]
  have hh := phase_neg_mul m ((r.val.2 : ℝ) / (r.val.1 : ℝ))
  linear_combination -(phase n ((g 0 0 : ℝ) / (r.val.1 : ℝ)) *
    seed n φ (scaledInversion (r.val.1 : ℝ) (by exact_mod_cast hc.ne') •
      horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy) * phase (-m) x) * hh

/-- The real-line row integral splits into its exact arithmetic phase and a universal modulus
kernel. This is the geometric factor subsequently collected into a finite Kloosterman sum. -/
lemma integral_rowFourierKernel_eq_geometric {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, rowFourierKernel n m φ r hy x) =
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ))) *
          ∫ t : ℝ, geometricFourierKernel n m φ (r.val.1 : ℝ)
            (by exact_mod_cast hc.ne') hy t := by
  simp_rw [rowFourierKernel_eq_geometric n m φ r hc hy]
  rw [integral_const_mul, integral_add_right_eq_self]

end

end Erdos287.MaassPoincare
