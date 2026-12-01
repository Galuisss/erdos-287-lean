module

public import Erdos287.MaassPoincare.Reflection
public import Erdos287.SpectralGap.Hecke.CuspPeriodic

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare MaassPoincare.Reflection
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma halfPlane_horocycle {x y : ℝ} (hy : 0 < y) :
    halfPlane (horocyclePoint x y hy) = horocyclePoint (-x) y hy := by
  apply UpperHalfPlane.ext
  rw [coe_halfPlane]
  apply Complex.ext <;> simp [horocyclePoint]

lemma heightFourierCoefficient_reflection_zero (F : UpperHalfPlane → ℂ)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (fun z => F (halfPlane z)) 0 y = heightFourierCoefficient F 0 y := by
  let f : ℝ → ℂ := fun x => F (horocyclePoint x y hy)
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  have hp : Function.Periodic f 1 := by
    intro x
    have he := hper 1 (horocyclePoint x y hy)
    simp only [Int.cast_one] at he
    rw [show (1 : ℝ) +ᵥ horocyclePoint x y hy = horocyclePoint (x + 1) y hy by
      simpa only [Int.cast_one] using (horocyclePoint_add_int 1 x y hy).symm] at he
    exact he
  simp only [heightFourierCoefficient, neg_zero, phase, Int.cast_zero, zero_mul,
    Complex.exp_zero, mul_one, hcoord, halfPlane_horocycle hy]
  change (∫ x in (0 : ℝ)..1, f (-x)) = ∫ x in (0 : ℝ)..1, f x
  rw [intervalIntegral.integral_comp_neg]
  simpa using hp.intervalIntegral_add_eq (-1) 0

lemma modularCuspChart_reflection {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    modularCuspChart hN (smoothReflection F) g z =
      modularCuspChart hN F (intConjugate g) (halfPlane z) := by
  change F.val (halfPlane (g • (widthDilation hN • z))) = _
  rw [← intConjugate_smul, halfPlane_widthDilation]
  rfl

/-- Genuine geometric reflection preserves every actual cusp constant-term condition. -/
theorem smoothReflection_allCuspidal {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hc : IsAllCuspidal hN F) : IsAllCuspidal hN (smoothReflection F) := by
  intro g y hy
  have he : modularCuspChart hN (smoothReflection F) g =
      fun z => modularCuspChart hN F (intConjugate g) (halfPlane z) :=
    funext (modularCuspChart_reflection hN F g)
  rw [he, heightFourierCoefficient_reflection_zero _ (modularCuspChart_periodic hN F (intConjugate g)) hy]
  exact hc (intConjugate g) y hy

end

end Erdos287.SpectralGap.Hecke
