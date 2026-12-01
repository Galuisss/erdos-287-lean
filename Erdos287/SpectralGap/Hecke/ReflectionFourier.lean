module

public import Erdos287.SpectralGap.Hecke.ReflectionCusp

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MaassPoincare MaassPoincare.Reflection

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma phase_neg_argument (n : ℤ) (x : ℝ) : phase n (-x) = phase (-n) x := by
  unfold phase
  congr 1
  push_cast
  ring

/-- Geometric reflection exchanges the actual positive and negative horizontal Fourier modes. -/
theorem heightFourierCoefficient_reflection (F : UpperHalfPlane → ℂ)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (fun z => F (halfPlane z)) n y = heightFourierCoefficient F (-n) y := by
  let G : UpperHalfPlane → ℂ := fun z => F z * phase n z.re
  have hG : ∀ k : ℤ, ∀ z, G ((k : ℝ) +ᵥ z) = G z := by
    intro k z
    change F ((k : ℝ) +ᵥ z) * phase n (((k : ℝ) +ᵥ z).re) = _
    rw [hper, UpperHalfPlane.vadd_re, add_comm (k : ℝ), phase_add_int]
  have hh := heightFourierCoefficient_reflection_zero G hG hy
  have hcoord (x : ℝ) : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).re = x := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  have hp0 (x : ℝ) : phase 0 x = 1 := by simp [phase]
  simp only [heightFourierCoefficient, G, halfPlane_re, hcoord, neg_zero, neg_neg, hp0, mul_one] at hh ⊢
  simp_rw [phase_neg_argument] at hh
  exact hh

end

end Erdos287.SpectralGap.Hecke
