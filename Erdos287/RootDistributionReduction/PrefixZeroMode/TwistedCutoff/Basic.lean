import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Phase
import Erdos287.RootDistributionReduction.CutoffEulerBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform

def twistedPhi (r : ℕ) (τ x : ℝ) : ℂ := DICutoff.schwartzPhi r x * physicalLogPhase τ x

theorem twistedPhi_contDiff (r : ℕ) (τ : ℝ) : ContDiff ℝ ∞ (twistedPhi r τ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · have he : twistedPhi r τ =ᶠ[nhds x] (fun _ ↦ (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds (show x < (1 / 2 : ℝ) by rw [hx]; norm_num)] with y hy
      simp only [twistedPhi, DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_left hy.le,
        Complex.ofReal_zero, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((DICutoff.schwartzPhi r).smooth ⊤).contDiffAt.mul (physicalLogPhase_contDiffAt τ hx)

theorem twistedPhi_hasCompactSupport (r : ℕ) (τ : ℝ) : HasCompactSupport (twistedPhi r τ) :=
  ((DICutoff.phi_hasCompactSupport r).comp_left Complex.ofReal_zero).mul_right

def twistedSchwartzPhi (r : ℕ) (τ : ℝ) : 𝓢(ℝ, ℂ) :=
  (twistedPhi_hasCompactSupport r τ).toSchwartzMap (twistedPhi_contDiff r τ)

@[simp] theorem twistedSchwartzPhi_apply (r : ℕ) (τ x : ℝ) :
    twistedSchwartzPhi r τ x = DICutoff.schwartzPhi r x * physicalLogPhase τ x := rfl

theorem twistedSchwartzPhi_tsupport (r : ℕ) (τ : ℝ) :
    tsupport (twistedSchwartzPhi r τ : ℝ → ℂ) ⊆ Icc (1 / 2 : ℝ) 5 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply DICutoff.support_phi_subset r
  intro hh
  exact hx (by simp only [twistedSchwartzPhi_apply, DICutoff.schwartzPhi_apply, hh,
    Complex.ofReal_zero, zero_mul])

theorem twistedSchwartzPhi_derivative_bound (r : ℕ) (hr : 12 ≤ r + 1) (τ : ℝ)
    (n : ℕ) (hn : n ≤ 12) {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 5) :
    ‖iteratedDeriv n (twistedSchwartzPhi r τ : ℝ → ℂ) x‖ ≤
      (40 * (r + 1 : ℝ) * (1 + |τ|)) ^ n := by
  have hx0 : 0 < x := by linarith [hx.1]
  change ‖iteratedDeriv n ((DICutoff.schwartzPhi r : ℝ → ℂ) * physicalLogPhase τ) x‖ ≤ _
  rw [iteratedDeriv_mul (((DICutoff.schwartzPhi r).smooth ⊤).contDiffAt.of_le (by simp))
    ((physicalLogPhase_contDiffAt τ hx0.ne').of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ range (n + 1), ‖(n.choose i : ℂ) *
        iteratedDeriv i (DICutoff.schwartzPhi r : ℝ → ℂ) x *
        iteratedDeriv (n - i) (physicalLogPhase τ) x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        (16 * (r + 1 : ℝ)) ^ i * (24 * (1 + |τ|)) ^ (n - i) := by
      apply sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (DICutoff.schwartzPhi_derivative_bound r i (by omega) x) (Nat.cast_nonneg _))
        (physicalLogPhase_derivative_bound τ hx.1 (n - i) (by omega)) (norm_nonneg _) (by positivity)
    _ = (16 * (r + 1 : ℝ) + 24 * (1 + |τ|)) ^ n := by
      rw [add_pow]
      apply sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [abs_nonneg τ, mul_nonneg hr0 (abs_nonneg τ)]

end

end Erdos287.PairPrimeMoment
