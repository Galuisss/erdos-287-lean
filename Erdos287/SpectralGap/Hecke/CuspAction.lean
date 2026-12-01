module

public import Erdos287.SpectralGap.Hecke.CuspPeriodic
public import Erdos287.SpectralGap.Hecke.SmoothAction
public import Erdos287.TauCetiPort.Hecke.CuspAffine

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma upperIntegral_normalized_row {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (U : UpperIntegral p) (x y : ℝ) (hy : 0 < y) :
    U.element hp • (widthDilation hN • horocyclePoint x y hy) =
      widthDilation hN • horocyclePoint
        ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / N)
        ((U.affineScale : ℝ) * y)
        (mul_pos (by exact_mod_cast U.affineScale_pos) hy) := by
  apply UpperHalfPlane.ext
  rw [U.coe_element_smul_affine hp, coe_widthDilation_smul, coe_widthDilation_smul]
  have hh : (horocyclePoint
      ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / N)
      ((U.affineScale : ℝ) * y) (mul_pos (by exact_mod_cast U.affineScale_pos) hy) : ℂ) =
        (U.affineScale : ℂ) * (horocyclePoint x y hy : ℂ) +
          ((U.affineShift : ℝ) / N : ℝ) := by
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_re, Complex.mul_im] <;> push_cast <;> ring
  rw [hh]
  have hNR : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp [hNR]

lemma prime_branch_cusp_integral_eq_zero {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (F : smoothL2Domain N) (hc : IsAllCuspidal hN F) (γ : SL(2, ℤ))
    (i : Option (Fin p)) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..(p : ℝ), F.val
      (primeReal hp i • (γ • (widthDilation hN • horocyclePoint x y hy)))) = 0 := by
  obtain ⟨δ, U, hfac⟩ := primeReal_mul_upper_factor hp i γ
  have ha : (0 : ℝ) < U.affineScale := by exact_mod_cast U.affineScale_pos
  have hk : (U.affineScale : ℝ) * (p : ℝ) = ((U.a ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast U.affineScale_mul_level
  have he (x : ℝ) : F.val
      (primeReal hp i • (γ • (widthDilation hN • horocyclePoint x y hy))) =
        modularCuspChart hN F δ (horocyclePoint
          ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / N)
          ((U.affineScale : ℝ) * y) (mul_pos ha hy)) := by
    rw [← realEmbedding_smul γ, ← mul_smul, hfac, mul_smul, realEmbedding_smul,
      upperIntegral_normalized_row hN hp U]
    rfl
  simp_rw [he]
  exact allCuspidal_affine_row_integral_eq_zero hN F hc δ hy ha
    ((U.affineShift : ℝ) / N) (p : ℝ) (U.a ^ 2) hk

lemma primeFunction_eq_sum {p : ℕ} (hp : 0 < p) (F : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    primeFunction hp F z = ∑ i : Option (Fin p), F (primeReal hp i • z) := by
  simp [Fintype.sum_option, primeFunction, dilationFunction, upperSum, primeReal]

/-- The native good-prime Hecke operator preserves classical vanishing of every actual cusp
constant term. -/
theorem smoothHeckeCorrespondence_allCuspidal {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) (hc : IsAllCuspidal hN F) :
    IsAllCuspidal hN (smoothHeckeCorrespondence hN hp.pos F) := by
  intro γ y hy
  let G := smoothHeckeCorrespondence hN hp.pos F
  let row : ℝ → ℂ := fun x => modularCuspChart hN G γ (horocyclePoint x y hy)
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  have hrow : Continuous row := by
    simpa only [hcoord] using ((modularCuspChart_coordinateSmooth hN G γ).horizontal y hy).continuous
  have hper : Function.Periodic row 1 := by
    intro x
    have hh := modularCuspChart_periodic hN G γ 1 (horocyclePoint x y hy)
    have he : (1 : ℝ) +ᵥ horocyclePoint x y hy = horocyclePoint (x + 1) y hy := by
      simpa only [Int.cast_one] using (horocyclePoint_add_int 1 x y hy).symm
    simpa only [Int.cast_one, he] using hh
  have hlong : (∫ x in (0 : ℝ)..(p : ℝ), row x) = 0 := by
    have he (x : ℝ) : row x = (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        ∑ i : Option (Fin p), F.val (primeReal hp.pos i •
          (γ • (widthDilation hN • horocyclePoint x y hy))) := by
      change G.val (γ • (widthDilation hN • horocyclePoint x y hy)) = _
      rw [show G.val = normalisedPrimeFunction hp.pos F.val from smoothHeckeCorrespondence_val hN hp hpN F]
      exact congrArg ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * ·) (primeFunction_eq_sum hp.pos F.val _)
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
    · simp only [prime_branch_cusp_integral_eq_zero hN hp.pos F hc γ, Finset.sum_const_zero, mul_zero]
    · intro i _
      have hs := (coordinateSmooth_realMobius
        ((coordinateSmooth_realMobius F.property.2.1 (primeReal hp.pos i)).mobius γ)
        (widthDilation hN)).horizontal y hy
      have hc1 : Continuous (fun x : ℝ => F.val (primeReal hp.pos i •
          (γ • (widthDilation hN • horocyclePoint x y hy)))) := by
        simpa only [hcoord] using hs.continuous
      exact hc1.intervalIntegrable 0 p
  have hz := periodic_integral_eq_zero_of_nat_multiple hrow hper hp.pos hlong
  simpa only [heightFourierCoefficient, phase, neg_zero, Int.cast_zero, zero_mul,
    Complex.exp_zero, mul_one, hcoord] using hz

end

end Erdos287.SpectralGap.Hecke
