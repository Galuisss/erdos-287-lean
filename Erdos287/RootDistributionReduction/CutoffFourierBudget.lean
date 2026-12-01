import Erdos287.DICutoff.Fourier
import Erdos287.DIThreshold
import Erdos287.DITail

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

theorem cutoffFourier_iteratedDeriv_bound (r j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j (fun x ↦ 𝓕 (DICutoff.schwartzPhi r) x) t‖ ≤ 5 * (40 : ℝ) ^ j := by
  let f := DICutoff.schwartzPhi r
  have hweighted (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n • f x) := by
    apply (f.integrable_pow_mul volume n).mono'
      (((continuous_id.pow n).smul f.continuous).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x ↦ by
      change ‖x ^ n • f x‖ ≤ ‖x‖ ^ n * ‖f x‖
      rw [norm_smul, norm_pow]
  have hder := Real.iteratedDeriv_fourier (f := (f : ℝ → ℂ)) (N := ⊤)
    (fun n hn ↦ hweighted n) (by simp : (j : ℕ∞) ≤ ⊤)
  rw [SchwartzMap.fourier_coe]
  rw [hder]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  let g := fun x : ℝ ↦ (-2 * Real.pi * Complex.I * x) ^ j • f x
  have hgc : Continuous g := by dsimp only [g]; fun_prop
  have hfs : HasCompactSupport (f : ℝ → ℂ) := (DICutoff.phi_hasCompactSupport r).comp_left Complex.ofReal_zero
  have hgs : HasCompactSupport g := hfs.smul_left (f := fun x : ℝ ↦ (-2 * Real.pi * Complex.I * x) ^ j)
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hzero (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 5) : ‖g x‖ = 0 := by
    have hz : f x = 0 := by
      change (DICutoff.phi r x : ℂ) = 0
      exact_mod_cast DICutoff.phi_derivative_zero_outside r 0 hx
    simp only [g, hz, smul_zero, norm_zero]
  change (∫ x, ‖g x‖) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ ≤ ∫ _x in Icc (0 : ℝ) 5, (40 : ℝ) ^ j := by
      apply setIntegral_mono_on hgi.norm.integrableOn (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro x hx
      have hp : ‖(-2 * Real.pi * Complex.I * x : ℂ)‖ ≤ 40 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1,
          abs_of_nonneg Real.pi_nonneg]
        norm_num
        have hh := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 2 * Real.pi by positivity)
        nlinarith only [hh, Real.pi_lt_four]
      have hf : ‖f x‖ ≤ 1 := by
        change ‖(DICutoff.phi r x : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (DICutoff.phi_bounds r x).1]
        exact (DICutoff.phi_bounds r x).2
      dsimp only [g]
      rw [norm_smul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) hf |>.trans' (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hp j) (norm_nonneg _))
    _ = _ := by simp

attribute [local irreducible] sieveDimension M26 DICutoff.order

/-- Beyond the actual small Mellin window, the original cutoff gives a
uniform saving large enough for all finite arithmetic labels. -/
theorem cutoffFourier_high_argument_bound_M26 {N t : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (ht : N ^ (2 * DITail.omega) ≤ |t|) :
    ‖𝓕 (DICutoff.schwartzPhi DICutoff.order) t‖ ≤ N ^ (-199 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have ht0 : 0 < |t| := (Real.rpow_pos_of_pos hN0 _).trans_le ht
  have hC := DIThreshold.cutoff_constant_le_M26 hN (j := DICutoff.order) (by unfold DICutoff.order; exact le_rfl)
  have hC' : 5 * (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order ≤ N := by
    have hp : 0 ≤ (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order := by positivity
    nlinarith only [hC, hp]
  have hpow : N ^ (200 : ℝ) ≤ |t| ^ DICutoff.order := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ N ^ (2 * DITail.omega)) ht DICutoff.order
    rw [← Real.rpow_mul_natCast hN0.le] at hh
    have he : 2 * DITail.omega * (DICutoff.order : ℝ) = 200 := by norm_num [DITail.omega, DICutoff.order]
    rwa [he] at hh
  calc
    _ ≤ 5 * (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order / |t| ^ DICutoff.order := by
      have hd := DICutoff.schwartzPhi_fourier_decay DICutoff.order DICutoff.order (Nat.le_succ _) (abs_pos.mp ht0)
      rw [div_pow] at hd
      simpa only [mul_div_assoc] using hd
    _ ≤ N / N ^ (200 : ℝ) := div_le_div₀ (by positivity) hC' (by positivity) hpow
    _ = N ^ (-199 : ℝ) := by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_sub hN0]
      norm_num

end

end Erdos287.PairPrimeMoment
