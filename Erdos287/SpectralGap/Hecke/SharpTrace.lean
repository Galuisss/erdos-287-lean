module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

noncomputable section

/-- The finite-cover trace is determined by its sharp norm bound and left-inverse identity. -/
lemma adjoint_eq_of_sharp_leftInverse {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (B : F →L[ℂ] E) (d : ℝ) (hd : 0 ≤ d)
    (hA : ∀ x, ‖A x‖ ^ 2 = d * ‖x‖ ^ 2)
    (hB : ‖B‖ ≤ Real.sqrt d) (hBA : ∀ x, B (A x) = (d : ℂ) • x) :
    B.adjoint = A := by
  ext x
  have hi : (inner ℂ (B.adjoint x) (A x)).re = d * ‖x‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hBA, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    change ((d : ℂ) * (‖x‖ : ℂ) ^ 2).re = d * ‖x‖ ^ 2
    simp [pow_two, Complex.mul_re]
  have hn : ‖B.adjoint x‖ ≤ Real.sqrt d * ‖x‖ := by
    apply (B.adjoint.le_opNorm x).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
    exact (ContinuousLinearMap.adjoint.norm_map B).le.trans hB
  have hs : ‖B.adjoint x‖ ^ 2 ≤ d * ‖x‖ ^ 2 := by
    calc
      _ ≤ (Real.sqrt d * ‖x‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg x))).mpr hn
      _ = _ := by rw [mul_pow, Real.sq_sqrt hd]
  have he := norm_sub_sq (𝕜 := ℂ) (B.adjoint x) (A x)
  change ‖B.adjoint x - A x‖ ^ 2 = ‖B.adjoint x‖ ^ 2 -
    2 * (inner ℂ (B.adjoint x) (A x)).re + ‖A x‖ ^ 2 at he
  have hz : ‖B.adjoint x - A x‖ = 0 := by
    rw [hi, hA] at he
    nlinarith [norm_nonneg (B.adjoint x - A x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end

end Erdos287.SpectralGap.Hecke
