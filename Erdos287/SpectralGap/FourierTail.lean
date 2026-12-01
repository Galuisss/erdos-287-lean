module

public import Erdos287.SpectralGap.CuspTail
public import Erdos287.SpectralGap.HilbertTail

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity ContinuousMap

noncomputable section

/-- Exact Parseval tail of the actual finite horocycle Fourier truncation. -/
theorem hasSum_horocycle_tail {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (I : Finset ℤ) :
    HasSum (fun n : ℤ => if n ∈ I then 0 else ‖coefficient F n y‖ ^ 2)
      (horizontalMass (fun z => F z - partialSum I F z) y) := by
  let f := horocycleFunction hF hper hy
  let x := toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f
  have hs := hasSum_hilbert_tail_norm_sq fourierBasis I x
  simp_rw [fourierBasis_repr] at hs
  have hcoeff (n : ℤ) : fourierCoeff x n = coefficient F n y := by
    rw [fourierCoeff_toLp]
    exact fourierCoeff_horocycleFunction hF hper hy n
  simp_rw [hcoeff] at hs
  have he : (∑ n ∈ I, coefficient F n y • fourierBasis n) =
      toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (circleProjection I f) := by
    rw [circleProjection_toLp]
    apply Finset.sum_congr rfl
    intro n hn
    rw [coe_fourierBasis, hcoeff]
  rw [he, ← circle_error_mass_eq_norm] at hs
  have hm := horocycle_error_mass_eq_circle hF hper hy I
  change horizontalMass (fun z => F z - partialSum I F z) y = _ at hm
  rwa [← hm] at hs

/-- A concrete symmetric horizontal frequency cutoff. -/
def horizontalCutoff (K : ℕ) : Finset ℤ := Finset.Icc (-(K : ℤ)) K

/-- Uniform high-frequency Fourier suppression by the actual horizontal Dirichlet energy. -/
theorem horizontal_fourier_tail_le {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (K : ℕ) :
    (K : ℝ) ^ 2 * horizontalMass (fun z => F z - partialSum (horizontalCutoff K) F z) y ≤
      horizontalMass (horizontalDerivative F) y := by
  let I := horizontalCutoff K
  have hs := (hasSum_horocycle_tail hF hper hy I).mul_left ((K : ℝ) ^ 2)
  have hD := hasSum_coefficient_sq hF.horizontalDerivative (horizontalDerivative_periodic hF hper) hy
  rw [← hs.tsum_eq, ← hD.tsum_eq]
  apply hs.summable.tsum_le_tsum _ hD.summable
  intro n
  by_cases hn : n ∈ I
  · rw [if_pos hn, mul_zero]
    exact sq_nonneg _
  · rw [if_neg hn]
    have hnI : ¬ (-(K : ℤ) ≤ n ∧ n ≤ K) := by simpa only [I, horizontalCutoff, Finset.mem_Icc] using hn
    have hKabs : (K : ℤ) ≤ |n| := by
      by_cases hnlo : n < -(K : ℤ)
      · have hh := neg_le_abs n
        omega
      · have hh := le_abs_self n
        omega
    have hKnorm : (K : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast hKabs
    have hpi : (1 : ℝ) ≤ ‖(2 * (Real.pi : ℂ))‖ := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hnorm : (K : ℝ) * ‖coefficient F n y‖ ≤ ‖coefficient (horizontalDerivative F) n y‖ := by
      rw [coefficient_horizontalDerivative hF hper]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
      have hf := mul_le_mul_of_nonneg_left hpi (norm_nonneg (n : ℂ))
      rw [mul_one] at hf
      exact mul_le_mul_of_nonneg_right (hKnorm.trans hf) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hnorm 2
    simpa only [mul_pow] using hsq

end

end Erdos287.SpectralGap
