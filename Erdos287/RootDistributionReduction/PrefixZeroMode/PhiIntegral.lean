import Erdos287.RootDistributionReduction.PrefixZeroMode.RoughCoprimeRatio

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

theorem continuous_ratioError_coefficients (s t : Finset ℕ) (a b : ℝ → ℕ → ℂ)
    (ha : ∀ m, Continuous (fun x ↦ a x m)) (hb : ∀ n, Continuous (fun x ↦ b x n))
    (q : ℕ) (ρ : (ZMod q)ˣ) : Continuous (fun x ↦ ratioError s t (a x) (b x) q ρ) := by
  simp_rw [ratioError_eq_kernel]
  exact continuous_finset_sum s fun m hm ↦ continuous_finset_sum t fun n hn ↦
    ((ha m).mul (hb n)).mul continuous_const

/-- The actual physical Phi costs its explicit mass, after the fixed-long-variable estimate. -/
theorem phi_integral_sum_norm_le {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ I, Continuous (F i)) (r : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hpoint : ∀ x : ℝ, 0 ≤ x → (∑ i ∈ I, ‖F i x‖) ≤ K) :
    (∑ i ∈ I, ‖∫ x : ℝ, (DICutoff.phi r x : ℂ) * F i x‖) ≤ 5 * K := by
  have hI (i : ι) (hi : i ∈ I) : Integrable (fun x : ℝ ↦ (DICutoff.phi r x : ℂ) * F i x) := by
    apply ((Complex.continuous_ofReal.comp (DICutoff.phi_contDiff r).continuous).mul (hF i hi)).integrable_of_hasCompactSupport
    exact ((DICutoff.phi_hasCompactSupport r).comp_left Complex.ofReal_zero).mul_right
  calc
    _ ≤ ∑ i ∈ I, ∫ x : ℝ, ‖(DICutoff.phi r x : ℂ) * F i x‖ :=
      sum_le_sum fun i hi ↦ norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ∑ i ∈ I, ‖(DICutoff.phi r x : ℂ) * F i x‖ :=
      (integral_finset_sum I (fun i hi ↦ (hI i hi).norm)).symm
    _ ≤ ∫ x : ℝ, DICutoff.phi r x * K := by
      apply integral_mono (integrable_finset_sum I (fun i hi ↦ (hI i hi).norm))
        ((DICutoff.phi_integrable r).mul_const K)
      intro x
      dsimp only
      have he : (∑ i ∈ I, ‖(DICutoff.phi r x : ℂ) * F i x‖) =
          DICutoff.phi r x * ∑ i ∈ I, ‖F i x‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (DICutoff.phi_bounds r x).1, mul_sum]
      rw [he]
      by_cases hx : 0 ≤ x
      · exact mul_le_mul_of_nonneg_left (hpoint x hx) (DICutoff.phi_bounds r x).1
      · rw [DICutoff.phi_eq_zero_left (r := r) (by linarith : x ≤ 1 / 2), zero_mul, zero_mul]
    _ = (∫ x : ℝ, DICutoff.phi r x) * K := integral_mul_const K _
    _ ≤ 5 * K := mul_le_mul_of_nonneg_right (DICutoff.phi_integral_le_five r) hK

end

end Erdos287.PairPrimeMoment
