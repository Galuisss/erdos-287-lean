module

public import Erdos287.SpectralGap.Hecke.CuspAction

@[expose] public section

namespace Erdos287.SpectralGap.Residual

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The exact mean under an affine change covering an integral number of periods. -/
lemma periodic_integral_affine {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f 1) {a : ℝ} (ha : a ≠ 0) (t L : ℝ) (k : ℕ)
    (hk : a * L = k) :
    (∫ x in (0 : ℝ)..L, f (a * x + t)) = (L : ℂ) * ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_mul_add f ha t, mul_zero, zero_add, hk]
  have he := hp.intervalIntegral_add_zsmul_eq (k : ℤ) t
    (fun u v => hf.intervalIntegrable u v)
  have hs := hp.intervalIntegral_add_eq t 0
  simp only [zero_add] at hs
  rw [hs] at he
  have ht : t + (k : ℤ) • (1 : ℝ) = (k : ℝ) + t := by simp [add_comm]
  rw [ht] at he
  rw [he]
  simp only [Complex.real_smul, zsmul_eq_mul, Int.cast_natCast]
  have hkC : (a : ℂ) * (L : ℂ) = (k : ℂ) := by exact_mod_cast hk
  rw [← hkC]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha]

lemma modularCusp_row_periodic {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => modularCuspChart hN F g (horocyclePoint x y hy)) 1 := by
  intro x
  have hh := modularCuspChart_periodic hN F g 1 (horocyclePoint x y hy)
  have he : (1 : ℝ) +ᵥ horocyclePoint x y hy = horocyclePoint (x + 1) y hy := by
    simpa only [Int.cast_one] using (horocyclePoint_add_int 1 x y hy).symm
  simpa only [Int.cast_one, he] using hh

lemma modularCusp_row_continuous {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x => modularCuspChart hN F g (horocyclePoint x y hy)) := by
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  simpa only [hcoord] using
    ((modularCuspChart_coordinateSmooth hN F g).horizontal y hy).continuous

lemma modularCusp_mean_eq_integral {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (modularCuspChart hN F g) 0 y =
      ∫ x in (0 : ℝ)..1, modularCuspChart hN F g (horocyclePoint x y hy) := by
  unfold heightFourierCoefficient
  simp only [phase, neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  rfl

/-- The mean of an actual cusp row, retaining its value after a rational affine change. -/
lemma modularCusp_affine_integral {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {y a : ℝ} (hy : 0 < y) (ha : 0 < a)
    (t L : ℝ) (k : ℕ) (hk : a * L = k) :
    (∫ x in (0 : ℝ)..L,
      modularCuspChart hN F g
        (horocyclePoint (a * x + t) (a * y) (mul_pos ha hy))) =
      (L : ℂ) * heightFourierCoefficient (modularCuspChart hN F g) 0 (a * y) := by
  rw [modularCusp_mean_eq_integral hN F g (mul_pos ha hy)]
  apply periodic_integral_affine ?_ (modularCusp_row_periodic hN F g (mul_pos ha hy))
    ha.ne' t L k hk
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, a * y⟩ : ℂ) =
      horocyclePoint x (a * y) (mul_pos ha hy) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (mul_pos ha hy)]
    rfl
  simpa only [hcoord] using
    ((modularCuspChart_coordinateSmooth hN F g).horizontal (a * y) (mul_pos ha hy)).continuous

/-- The actual target cusp in the integral upper-triangular factorisation of a prime branch. -/
def primeCuspTarget {p : ℕ} (hp : 0 < p) (g : SL(2, ℤ)) (i : Option (Fin p)) : SL(2, ℤ) :=
  (primeReal_mul_upper_factor hp i g).choose

/-- The actual positive integral upper-triangular part of the same prime branch. -/
def primeCuspUpper {p : ℕ} (hp : 0 < p) (g : SL(2, ℤ)) (i : Option (Fin p)) :
    UpperIntegral p :=
  (primeReal_mul_upper_factor hp i g).choose_spec.choose

lemma primeCusp_factor {p : ℕ} (hp : 0 < p) (g : SL(2, ℤ)) (i : Option (Fin p)) :
    primeReal hp i * realEmbedding g =
      realEmbedding (primeCuspTarget hp g i) * (primeCuspUpper hp g i).element hp :=
  (primeReal_mul_upper_factor hp i g).choose_spec.choose_spec

/-- Exact constant-term transport of each actual integral prime-Hecke branch. -/
theorem prime_branch_cusp_mean {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (F : smoothL2Domain N) (g : SL(2, ℤ)) (i : Option (Fin p))
    {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..(p : ℝ), F.val
      (primeReal hp i • (g • (widthDilation hN • horocyclePoint x y hy)))) =
      (p : ℂ) * heightFourierCoefficient
        (modularCuspChart hN F (primeCuspTarget hp g i)) 0
        ((primeCuspUpper hp g i).affineScale * y) := by
  let U := primeCuspUpper hp g i
  have ha : (0 : ℝ) < U.affineScale := by exact_mod_cast U.affineScale_pos
  have hk : (U.affineScale : ℝ) * (p : ℝ) = ((U.a ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast U.affineScale_mul_level
  have he (x : ℝ) : F.val
      (primeReal hp i • (g • (widthDilation hN • horocyclePoint x y hy))) =
        modularCuspChart hN F (primeCuspTarget hp g i) (horocyclePoint
          ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / N)
          ((U.affineScale : ℝ) * y) (mul_pos ha hy)) := by
    rw [← realEmbedding_smul g, ← mul_smul, primeCusp_factor hp g i, mul_smul,
      realEmbedding_smul, Hecke.upperIntegral_normalized_row hN hp U]
    rfl
  simp_rw [he]
  exact modularCusp_affine_integral hN F (primeCuspTarget hp g i) hy ha
    ((U.affineShift : ℝ) / N) (p : ℝ) (U.a ^ 2) hk

/-- The native good-prime Hecke map on the complete collection of actual cusp means. -/
theorem smoothHecke_cusp_mean {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) (g : SL(2, ℤ))
    {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient
      (modularCuspChart hN (Hecke.smoothHeckeCorrespondence hN hp.pos F) g) 0 y =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ * ∑ i : Option (Fin p),
        heightFourierCoefficient (modularCuspChart hN F (primeCuspTarget hp.pos g i)) 0
          ((primeCuspUpper hp.pos g i).affineScale * y) := by
  let G := Hecke.smoothHeckeCorrespondence hN hp.pos F
  let row : ℝ → ℂ := fun x => modularCuspChart hN G g (horocyclePoint x y hy)
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  have hrow : Continuous row := by
    simpa only [hcoord] using
      ((modularCuspChart_coordinateSmooth hN G g).horizontal y hy).continuous
  have hlong := (modularCusp_row_periodic hN G g hy).intervalIntegral_add_zsmul_eq
    (p : ℤ) 0 (fun u v => hrow.intervalIntegrable u v)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at hlong
  have he (x : ℝ) : row x = (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
      ∑ i : Option (Fin p), F.val (primeReal hp.pos i •
        (g • (widthDilation hN • horocyclePoint x y hy))) := by
    change G.val (g • (widthDilation hN • horocyclePoint x y hy)) = _
    rw [show G.val = normalisedPrimeFunction hp.pos F.val from
      Hecke.smoothHeckeCorrespondence_val hN hp hpN F]
    exact congrArg ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * ·) (Hecke.primeFunction_eq_sum hp.pos F.val _)
  have hsum : (∫ x in (0 : ℝ)..(p : ℝ), row x) =
      (p : ℂ) * ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * ∑ i : Option (Fin p),
        heightFourierCoefficient (modularCuspChart hN F (primeCuspTarget hp.pos g i)) 0
          ((primeCuspUpper hp.pos g i).affineScale * y)) := by
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · simp_rw [prime_branch_cusp_mean hN hp.pos F g _ hy]
      rw [← Finset.mul_sum]
      ring
    · intro i _
      have hs := (coordinateSmooth_realMobius
        ((coordinateSmooth_realMobius F.property.2.1 (primeReal hp.pos i)).mobius g)
        (widthDilation hN)).horizontal y hy
      have hc : Continuous (fun x : ℝ => F.val (primeReal hp.pos i •
          (g • (widthDilation hN • horocyclePoint x y hy)))) := by
        simpa only [hcoord] using hs.continuous
      exact hc.intervalIntegrable 0 p
  rw [modularCusp_mean_eq_integral hN G g hy]
  apply mul_left_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  exact hlong.symm.trans hsum

end

end Erdos287.SpectralGap.Residual
