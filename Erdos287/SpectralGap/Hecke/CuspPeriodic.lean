module

public import Erdos287.SpectralGap.SmoothCuspCharacterization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare
open scoped MatrixGroups

noncomputable section

lemma periodic_integral_affine_eq_zero {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f 1) (hz : (∫ x in (0 : ℝ)..1, f x) = 0)
    {a : ℝ} (ha : a ≠ 0) (t : ℝ) (L : ℝ) (k : ℕ) (hk : a * L = k) :
    (∫ x in (0 : ℝ)..L, f (a * x + t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_add f ha t, mul_zero, zero_add, hk]
  have he := hp.intervalIntegral_add_zsmul_eq (k : ℤ) t (fun u v => hf.intervalIntegrable u v)
  have hs := hp.intervalIntegral_add_eq t 0
  simp only [zero_add] at hs
  rw [hs, hz, smul_zero] at he
  have ht : t + (k : ℤ) • (1 : ℝ) = (k : ℝ) + t := by simp [add_comm]
  rw [ht] at he
  rw [he, smul_zero]

lemma periodic_integral_eq_zero_of_nat_multiple {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f 1) {p : ℕ} (hp : 0 < p)
    (hz : (∫ x in (0 : ℝ)..(p : ℝ), f x) = 0) :
    (∫ x in (0 : ℝ)..1, f x) = 0 := by
  have he := hper.intervalIntegral_add_zsmul_eq (p : ℤ) 0 (fun u v => hf.intervalIntegrable u v)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at he
  rw [hz] at he
  have hc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact (mul_eq_zero.mp he.symm).resolve_left hc

/-- Every actual all-cuspidal smooth row remains mean-zero after a rational affine change,
when integrated over a common integral multiple of the transformed period. -/
theorem allCuspidal_affine_row_integral_eq_zero {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) (hc : IsAllCuspidal hN F) (g : SL(2, ℤ))
    {y a : ℝ} (hy : 0 < y) (ha : 0 < a) (t L : ℝ) (k : ℕ) (hk : a * L = k) :
    (∫ x in (0 : ℝ)..L,
      modularCuspChart hN F g (horocyclePoint (a * x + t) (a * y) (mul_pos ha hy))) = 0 := by
  let f : ℝ → ℂ := fun x => modularCuspChart hN F g (horocyclePoint x (a * y) (mul_pos ha hy))
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, a * y⟩ : ℂ) =
      horocyclePoint x (a * y) (mul_pos ha hy) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (mul_pos ha hy)]
    rfl
  have hsm := (modularCuspChart_coordinateSmooth hN F g).horizontal (a * y) (mul_pos ha hy)
  have hf : Continuous f := by simpa only [hcoord] using hsm.continuous
  have hp : Function.Periodic f 1 := by
    intro x
    have he := modularCuspChart_periodic hN F g 1 (horocyclePoint x (a * y) (mul_pos ha hy))
    have hh : (1 : ℝ) +ᵥ horocyclePoint x (a * y) (mul_pos ha hy) =
        horocyclePoint (x + 1) (a * y) (mul_pos ha hy) := by
      simpa only [Int.cast_one] using
        (horocyclePoint_add_int 1 x (a * y) (mul_pos ha hy)).symm
    simpa only [Int.cast_one, hh] using he
  have hz : (∫ x in (0 : ℝ)..1, f x) = 0 := by
    have hh := hc g (a * y) (mul_pos ha hy)
    simpa only [heightFourierCoefficient, phase, neg_zero, Int.cast_zero, zero_mul,
      Complex.exp_zero, mul_one, hcoord] using hh
  exact periodic_integral_affine_eq_zero hf hp hz ha.ne' t L k hk

end

end Erdos287.SpectralGap.Hecke
