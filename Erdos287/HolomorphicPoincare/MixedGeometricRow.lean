module

public import Erdos287.HolomorphicPoincare.GeometricRow
public import Erdos287.MaassPoincare.MixedRowUnfolding

/-! Actual real slash summands and holomorphic Bruhat geometry at the normalized second cusp. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer
open scoped MatrixGroups ModularForm

def realHolomorphicTerm (w n : ℕ) (g : SL(2, ℝ)) (z : UpperHalfPlane) : ℂ :=
  seed n (g • z) * ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ (-((2 * w : ℕ) : ℤ))

theorem realHolomorphicTerm_eq_slash (w n : ℕ) (g : SL(2, ℝ)) :
    realHolomorphicTerm w n g = seed n ∣[((2 * w : ℕ) : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ g) := by
  funext z
  have he : Matrix.SpecialLinearGroup.mapGL ℝ g = (g : GL (Fin 2) ℝ) := by
    ext i j
    rfl
  have ha : (g : GL (Fin 2) ℝ) • z = g • z := by
    change (g : GL (Fin 2) ℝ) • z = Matrix.SpecialLinearGroup.mapGL ℝ g • z
    rw [he]
  simp only [ModularForm.slash_apply]
  simpa [realHolomorphicTerm, UpperHalfPlane.σ, UpperHalfPlane.denom, he, ha,
    -Matrix.SpecialLinearGroup.map_apply_coe]

def realRowFourierKernel (w n : ℕ) (m : ℤ) (g : SL(2, ℝ))
    {y : ℝ} (hy : 0 < y) (x : ℝ) : ℂ :=
  realHolomorphicTerm w n g (horocyclePoint x y hy) * phase (-m) x

theorem realRowFourierKernel_eq_geometric (w n : ℕ) (m : ℤ) (g : SL(2, ℝ))
    (hc : g 1 0 ≠ 0) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    realRowFourierKernel w n m g hy x =
      (phase n (g 0 0 / g 1 0) * phase m (g 1 1 / g 1 0)) *
        geometricKernel w n m (g 1 0) hc hy (x + g 1 1 / g 1 0) := by
  have hseed : seed n (g • horocyclePoint x y hy) =
      phase n (g 0 0 / g 1 0) * seed n (scaledInversion (g 1 0) hc •
        horocyclePoint (x + g 1 1 / g 1 0) y hy) := by
    conv_lhs => rw [real_specialLinear_factorization g hc]
    rw [mul_smul, mul_smul,
      realTranslation_smul, realTranslation_smul, seed_realTranslate, ← horocyclePoint_add]
  have hden : (g 1 0 : ℂ) * (horocyclePoint x y hy : ℂ) + (g 1 1 : ℂ) =
      (g 1 0 : ℂ) * (horocyclePoint (x + g 1 1 / g 1 0) y hy : ℂ) := by
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_re, Complex.mul_im]
    field_simp
  unfold realRowFourierKernel realHolomorphicTerm geometricKernel
  rw [hseed, hden, phase_add]
  have hh := phase_neg_mul m (g 1 1 / g 1 0)
  linear_combination -(phase n (g 0 0 / g 1 0) *
    seed n (scaledInversion (g 1 0) hc • horocyclePoint (x + g 1 1 / g 1 0) y hy) *
      ((g 1 0 : ℂ) * (horocyclePoint (x + g 1 1 / g 1 0) y hy : ℂ)) ^
        (-((2 * w : ℕ) : ℤ)) * phase (-m) x) * hh

theorem integral_realRowFourierKernel (w n : ℕ) (m : ℤ) (g : SL(2, ℝ))
    (hc : g 1 0 ≠ 0) {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, realRowFourierKernel w n m g hy x) =
      (phase n (g 0 0 / g 1 0) * phase m (g 1 1 / g 1 0)) *
        ∫ t : ℝ, geometricKernel w n m (g 1 0) hc hy t := by
  simp_rw [realRowFourierKernel_eq_geometric w n m g hc hy]
  rw [integral_const_mul, integral_add_right_eq_self]

theorem realRowFourierKernel_integrable {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    (g : SL(2, ℝ)) (hc : g 1 0 ≠ 0) {y : ℝ} (hy : 0 < y) :
    Integrable (realRowFourierKernel w n m g hy) := by
  change Integrable (fun x => realRowFourierKernel w n m g hy x)
  simp_rw [realRowFourierKernel_eq_geometric w n m g hc hy]
  exact ((geometricKernel_integrable hw n m (g 1 0) hc hy).comp_add_right _).const_mul _

theorem mixed_holomorphic_row_geometry {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (w n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    realRowFourierKernel w n m (r.element hu) hy x =
      (phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        geometricKernel w n m (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy
          (x + (r.d : ℝ) / ((v : ℝ) * r.c)) := by
  have hc : r.element hu 1 0 ≠ 0 := by
    rw [mixed_element_bottomLeft]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq
  have he := realRowFourierKernel_eq_geometric w n m (r.element hu) hc hy x
  rw [(mixed_element_ratios r hu hq).1, (mixed_element_ratios r hu hq).2] at he
  simpa only [mixed_element_bottomLeft] using he

end
end Erdos287.HolomorphicPoincare
