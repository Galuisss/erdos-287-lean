import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Budget
import Erdos287.RootDistributionReduction.ModerateTypeI.FourierMoment
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

theorem typeISecond_fourier_weighted6_envelope (f : 𝓢(ℝ, ℂ)) {A : ℝ}
    (hb : ∀ t, ‖(𝓕 f) t‖ ≤ A) (hw : ∀ t, |t| ^ 8 * ‖(𝓕 f) t‖ ≤ A) (t : ℝ) :
    (1 + |t|) ^ 6 * ‖(𝓕 f) t‖ ≤ (2 : ℝ) ^ 7 * A / (1 + t ^ 2) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hb 0)
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, abs_nonneg t, sq_abs t]
    calc
      _ ≤ (2 : ℝ) ^ 6 * A * 2 := by gcongr <;> linarith only [ht, ht2, hb t, hA]
      _ = _ := by ring
  · have ht1 : 1 ≤ |t| := (lt_of_not_ge ht).le
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_abs t]
    calc
      _ ≤ (2 * |t|) ^ 6 * ‖(𝓕 f) t‖ * (2 * t ^ 2) := by gcongr <;> linarith only [ht1, ht2]
      _ = (2 : ℝ) ^ 7 * (|t| ^ 8 * ‖(𝓕 f) t‖) := by
        rw [mul_pow, show (8 : ℕ) = 6 + 2 by norm_num, pow_add, sq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw t) (by positivity)

theorem typeISecond_fourier_weighted6_integrable (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ 6 * ‖(𝓕 f) t‖) := by
  let A := (∫ x : ℝ, ‖f x‖) + ∫ x : ℝ, ‖iteratedDeriv 8 (f : ℝ → ℂ) x‖
  have h0 : 0 ≤ ∫ x : ℝ, ‖f x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h8 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv 8 (f : ℝ → ℂ) x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hb (t : ℝ) : ‖(𝓕 f) t‖ ≤ A :=
    (Real.norm_fourier_le_integral_norm _ _).trans (by dsimp only [A]; linarith only [h8])
  have hw (t : ℝ) : |t| ^ 8 * ‖(𝓕 f) t‖ ≤ A :=
    (schwartz_fourier_weighted_bound f 8 t).trans (by dsimp only [A]; linarith only [h0])
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 7 * A)).mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv] using typeISecond_fourier_weighted6_envelope f hb hw t

def typeISecondLogPhiProfile (r : ℕ) (u : ℝ) : ℂ := DICutoff.schwartzPhi r (Real.exp u)

theorem typeISecondLogPhiProfile_contDiff (r : ℕ) : ContDiff ℝ ∞ (typeISecondLogPhiProfile r) :=
  ((DICutoff.schwartzPhi r).smooth ⊤).comp Real.contDiff_exp

theorem typeISecondLogPhiProfile_support (r : ℕ) :
    Function.support (typeISecondLogPhiProfile r) ⊆ Icc (-1 : ℝ) 4 := by
  intro u hu
  have hφ : DICutoff.phi r (Real.exp u) ≠ 0 := by
    intro hz
    exact hu (by simp only [typeISecondLogPhiProfile, DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
  have hs := DICutoff.support_phi_subset r hφ
  have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hs.1
  have hhi := Real.log_le_log (Real.exp_pos u) hs.2
  rw [Real.log_exp] at hlo hhi
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog5 : Real.log (5 : ℝ) ≤ 4 := by
    simpa only [show (5 : ℝ) - 1 = 4 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one] at hlo
  exact ⟨by linarith, hhi.trans hlog5⟩

def typeISecondLogPhiSchwartz (r : ℕ) : 𝓢(ℝ, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (typeISecondLogPhiProfile_support r)).toSchwartzMap (typeISecondLogPhiProfile_contDiff r)

@[simp] theorem typeISecondLogPhiSchwartz_apply (r : ℕ) (u : ℝ) :
    typeISecondLogPhiSchwartz r u = DICutoff.schwartzPhi r (Real.exp u) := rfl

def typeISecondLogPhiDensity (r : ℕ) (t : ℝ) : ℂ := (𝓕 (typeISecondLogPhiSchwartz r)) t

theorem typeISecondLogPhi_mellin_inverse (r : ℕ) {x : ℝ} (hx : 0 < x) :
    DICutoff.schwartzPhi r x = ∫ t : ℝ,
      geometricMellinPhase t x * typeISecondLogPhiDensity r t := by
  have hi := DFunLike.congr_fun (FourierTransform.fourierInv_fourier_eq
    (F := 𝓢(ℝ, ℂ)) (typeISecondLogPhiSchwartz r)) (Real.log x)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  simpa only [typeISecondLogPhiSchwartz_apply, Real.exp_log hx, RCLike.inner_apply,
    conj_trivial, smul_eq_mul, geometricMellinPhase, typeISecondLogPhiDensity,
    mul_assoc, mul_comm, mul_left_comm] using hi.symm

attribute [local irreducible] DICutoff.order fixedSourceConstant

theorem typeIFirstMellinDensity_weighted6_envelope (τ a t : ℝ) :
    (1 + |t|) ^ 6 * ‖typeIFirstMellinDensity DICutoff.order τ a t‖ ≤
      (2 : ℝ) ^ 7 * (fixedSourceConstant ^ 6 * (1 + |τ|) ^ 12 / (1 + |a|) ^ 2) /
        (1 + t ^ 2) := by
  apply typeISecond_fourier_weighted6_envelope
  · intro s
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 0) (by norm_num)
  · intro s
    exact (schwartz_fourier_weighted_bound _ 8 s).trans
      (typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 8) (by norm_num))

end

end Erdos287.PairPrimeMoment
