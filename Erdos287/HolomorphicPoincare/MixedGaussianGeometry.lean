import Erdos287.HolomorphicPoincare.MixedFourierParameters
import Erdos287.HolomorphicPoincare.MixedRowUnfolding
import Erdos287.HolomorphicPoincare.GaussianGeometry
import Erdos287.HolomorphicPoincare.GaussianSeed

/-! Exact Gaussian slash summands in the actual mixed real Bruhat cells. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm

set_option backward.isDefEq.respectTransparency false

def realGaussianTerm (n : ℕ) (ε : ℝ) (g : SL(2, ℝ)) (z : UpperHalfPlane) : ℂ :=
  realHolomorphicTerm 1 n g z * (Real.exp (-ε / (g • z).im) : ℂ)

theorem realGaussianTerm_eq_slash (n : ℕ) (ε : ℝ) (g : SL(2, ℝ)) :
    realGaussianTerm n ε g = gaussianSeed n ε ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ g := by
  funext z
  rw [real_slash_apply]
  simp only [realGaussianTerm, realHolomorphicTerm, gaussianSeed, Nat.reduceMul, Nat.cast_ofNat]
  ac_rfl

theorem gaussianTerm_slash_relativeElement {u v : ℕ} (w r : Data u v) (hu : 0 < u) (n : ℕ) (ε : ℝ) :
    gaussianTerm n ε (mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩)
        ∣[(2 : ℤ)] normalizerGL w hu = realGaussianTerm n ε (r.element hu) := by
  funext z
  rw [show normalizerGL w hu = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu) from rfl,
    real_slash_apply]
  have hheight : height (mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩)
      (w.element hu • z) = (r.element hu • z).im := by
    rw [height_mk, ← CuspNormalizer.realEmbedding_smul, ← mul_smul, Data.realEmbedding_relativeElement_mul]
  have hhol := congrFun (slash_relativeElement_eq_realHolomorphicTerm w r hu 1 n) z
  rw [show normalizerGL w hu = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu) from rfl,
    real_slash_apply] at hhol
  norm_num only [Nat.reduceMul, Nat.cast_ofNat] at hhol
  change (term 1 n (mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩)
      (w.element hu • z) * (Real.exp (-ε / height (mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩)
        (w.element hu • z)) : ℂ)) * _ = _
  rw [hheight]
  change ((seed n ∣[(2 : ℤ)] (Data.relativeElement w r)) (w.element hu • z) * _ ) * _ = _
  rw [mul_right_comm, hhol]
  rfl

theorem realGaussianTerm_rightTranslation (n : ℕ) (ε : ℝ) (g : SL(2, ℝ)) (k : ℝ) (z : UpperHalfPlane) :
    realGaussianTerm n ε (g * realTranslation k) z = realGaussianTerm n ε g (k +ᵥ z) := by
  simp only [realGaussianTerm, realHolomorphicTerm_rightTranslation, mul_smul, realTranslation_smul]

theorem realGaussianTerm_eq_line (n : ℕ) (ε : ℝ) (g : SL(2, ℝ)) (hc : g 1 0 ≠ 0)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    realGaussianTerm n ε g (horocyclePoint x y hy) = phase n (g 0 0 / g 1 0) *
      ((1 / (g 1 0 : ℂ) ^ 2) * gaussianLineKernel n (g 1 0) ε y (x + g 1 1 / g 1 0)) := by
  have hhol := realRowFourierKernel_eq_geometric 1 n 0 g hc hy x
  simp only [realRowFourierKernel, neg_zero, phase_zero, mul_one] at hhol
  have hheight : (g • horocyclePoint x y hy).im =
      (scaledInversion (g 1 0) hc • horocyclePoint (x + g 1 1 / g 1 0) y hy).im := by
    conv_lhs => rw [real_specialLinear_factorization g hc]
    rw [mul_smul, mul_smul, realTranslation_smul, realTranslation_smul, ← horocyclePoint_add, vadd_im]
  rw [realGaussianTerm, hhol, hheight, mul_assoc, gaussianGeometricKernel_eq_line n ε hc hy]

theorem mixedGaussianTerm_eq_line {u v : ℕ} (r : Data u v) (hu : 0 < u) (hq : (v : ℝ) * r.c ≠ 0)
    (n : ℕ) (ε : ℝ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    realGaussianTerm n ε (r.element hu) (horocyclePoint x y hy) =
      phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) *
        ((1 / ((Real.sqrt (u : ℝ) * ((v : ℝ) * r.c) : ℝ) : ℂ) ^ 2) *
          gaussianLineKernel n (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c)) ε y (x + (r.d : ℝ) / ((v : ℝ) * r.c))) := by
  have hc : r.element hu 1 0 ≠ 0 := by
    rw [mixed_element_bottomLeft]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq
  have he := realGaussianTerm_eq_line n ε (r.element hu) hc hy x
  rw [(mixed_element_ratios r hu hq).1, (mixed_element_ratios r hu hq).2] at he
  simpa only [mixed_element_bottomLeft] using he

end
end Erdos287.HolomorphicPoincare
