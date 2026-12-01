module

public import Erdos287.HolomorphicPoincare.MixedGeometricRow

/-! Absolute real-line Fourier unfolding of actual mixed holomorphic rows. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer
open scoped MatrixGroups ModularForm

theorem realHolomorphicTerm_rightTranslation (w n : ℕ) (g : SL(2, ℝ)) (k : ℝ) (z : UpperHalfPlane) :
    realHolomorphicTerm w n (g * realTranslation k) z = realHolomorphicTerm w n g (k +ᵥ z) := by
  have hden : (((g * realTranslation k) 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((g * realTranslation k) 1 1 : ℝ) : ℂ) = (g 1 0 : ℂ) * ((k +ᵥ z : UpperHalfPlane) : ℂ) + (g 1 1 : ℂ) := by
    change (((g.val * !![1, k; 0, 1]) 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((g.val * !![1, k; 0, 1]) 1 1 : ℝ) : ℂ) = _
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  simp only [realHolomorphicTerm, mul_smul, realTranslation_smul, hden]

theorem realHolomorphicTerm_mixed_rightShift {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (w n : ℕ) (k : ℤ) (z : UpperHalfPlane) :
    realHolomorphicTerm w n ((r.rightShift k).element hu) z =
      realHolomorphicTerm w n (r.element hu) ((k : ℝ) +ᵥ z) := by
  rw [mixed_rightShift_element, realHolomorphicTerm_rightTranslation]

theorem hasSum_mixed_holomorphic_shifted_fourier {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => fourierCoefficient (realHolomorphicTerm w n ((r.rightShift k).element hu)) m hy)
      ((phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        ∫ t : ℝ, geometricKernel w n m (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy t) := by
  have hc : r.element hu 1 0 ≠ 0 := by
    rw [mixed_element_bottomLeft]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq
  have hh := (realRowFourierKernel_integrable hw n m (r.element hu) hc hy).hasSum_intervalIntegral_comp_add_int
  have he : (fun k : ℤ => ∫ x in (0 : ℝ)..1, realRowFourierKernel w n m (r.element hu) hy (x + k)) =
      fun k : ℤ => fourierCoefficient (realHolomorphicTerm w n ((r.rightShift k).element hu)) m hy := by
    funext k
    unfold fourierCoefficient
    congr 1
    funext x
    dsimp only [realRowFourierKernel]
    rw [realHolomorphicTerm_mixed_rightShift, ← horocyclePoint_add_int, phase_add_int]
  rw [he] at hh
  convert hh using 1
  simp_rw [mixed_holomorphic_row_geometry r hu hq w n m hy]
  rw [integral_const_mul, integral_add_right_eq_self]

end
end Erdos287.HolomorphicPoincare
