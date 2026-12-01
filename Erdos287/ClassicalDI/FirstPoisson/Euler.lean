import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Euler
import Erdos287.RootDistributionReduction.ModerateTypeI.SchwartzTail

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open Finset Set MeasureTheory
open Erdos287.PairPrimeMoment
open scoped ContDiff SchwartzMap FourierTransform

theorem physicalLogPhase_derivative_budget (N : ℕ) (τ : ℝ) {x : ℝ}
    (hx : (1 / 2 : ℝ) ≤ x) (n : ℕ) (hn : n ≤ N) :
    ‖iteratedDeriv n (physicalLogPhase τ) x‖ ≤ (2 * N * (1 + |τ|)) ^ n := by
  have hx0 : 0 < x := by linarith
  have hxC : ‖(x : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact (inv_le_comm₀ hx0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have hcoef : ‖logPhaseDerivativeCoefficient τ n‖ ≤ ((N : ℝ) * (1 + |τ|)) ^ n := by
    rw [logPhaseDerivativeCoefficient, norm_prod]
    calc
      _ ≤ ∏ _j ∈ range n, ((N : ℝ) * (1 + |τ|)) := by
        apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        intro j hj
        have hjn := mem_range.mp hj
        have hτ : ‖Complex.I * (τ : ℂ)‖ = |τ| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hh := norm_sub_le (Complex.I * (τ : ℂ)) (j : ℂ)
        rw [hτ, Complex.norm_natCast] at hh
        have hjR : (j : ℝ) + 1 ≤ N := by exact_mod_cast (show j + 1 ≤ N by omega)
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
        nlinarith [abs_nonneg τ, mul_nonneg (sub_nonneg.mpr hN1) (abs_nonneg τ)]
      _ = _ := by simp
  rw [physicalLogPhase_iteratedDeriv τ n hx0, norm_mul, norm_mul, physicalLogPhase_norm,
    mul_one, zpow_neg, zpow_natCast, norm_inv, norm_pow]
  calc
    _ ≤ ((N : ℝ) * (1 + |τ|)) ^ n * (2 : ℝ) ^ n := by
      apply mul_le_mul hcoef
      · simpa only [norm_inv, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hxC n
      · positivity
      · positivity
    _ = _ := by rw [← mul_pow]; congr 1; ring

theorem twistedPhi_derivative_budget (r N : ℕ) (hr : N ≤ r + 1) (τ : ℝ)
    (n : ℕ) (hn : n ≤ N) {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 5) :
    ‖iteratedDeriv n (twistedSchwartzPhi r τ : ℝ → ℂ) x‖ ≤
      ((16 * (r + 1 : ℝ) + 2 * N) * (1 + |τ|)) ^ n := by
  have hx0 : 0 < x := by linarith [hx.1]
  change ‖iteratedDeriv n ((DICutoff.schwartzPhi r : ℝ → ℂ) * physicalLogPhase τ) x‖ ≤ _
  rw [iteratedDeriv_mul (((DICutoff.schwartzPhi r).smooth ⊤).contDiffAt.of_le (by simp))
    ((physicalLogPhase_contDiffAt τ hx0.ne').of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ range (n + 1), ‖(n.choose i : ℂ) *
        iteratedDeriv i (DICutoff.schwartzPhi r : ℝ → ℂ) x *
        iteratedDeriv (n - i) (physicalLogPhase τ) x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        (16 * (r + 1 : ℝ)) ^ i * (2 * N * (1 + |τ|)) ^ (n - i) := by
      apply sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (DICutoff.schwartzPhi_derivative_bound r i (by omega) x)
          (Nat.cast_nonneg _))
        (physicalLogPhase_derivative_budget N τ hx.1 (n - i) (by omega)) (norm_nonneg _)
        (by positivity)
    _ = (16 * (r + 1 : ℝ) + 2 * N * (1 + |τ|)) ^ n := by
      rw [add_pow]
      apply sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [abs_nonneg τ, mul_nonneg (show 0 ≤ 16 * (r + 1 : ℝ) by positivity) (abs_nonneg τ)]

def eulerBudget (r N : ℕ) (τ : ℝ) : ℝ :=
  5 * (((N : ℝ) + 6) * (16 * (r + 1 : ℝ) + 2 * N)) ^ N * (1 + |τ|) ^ N

theorem eulerBudget_nonneg (r N : ℕ) (τ : ℝ) : 0 ≤ eulerBudget r N τ := by
  unfold eulerBudget; positivity

theorem twistedEuler_derivative_l1_budget (r N : ℕ) (hr : N ≤ r + 1) (τ : ℝ)
    (e n : ℕ) (hen : e + n ≤ N) :
    (∫ x : ℝ, ‖iteratedDeriv n ((schwartzEuler^[e]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x‖) ≤
      eulerBudget r N τ := by
  let K : ℝ := (16 * (r + 1 : ℝ) + 2 * N) * (1 + |τ|)
  have hK : 1 ≤ K := by
    have hr0 := Nat.cast_nonneg (α := ℝ) r
    have hN0 := Nat.cast_nonneg (α := ℝ) N
    dsimp only [K]
    nlinarith [abs_nonneg τ, mul_nonneg (show 0 ≤ 16 * (r + 1 : ℝ) + 2 * N by positivity) (abs_nonneg τ)]
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[e]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x‖ ≤
        (((N : ℝ) + 6) * K) ^ N := by
    have hf (i : ℕ) (hi : i ≤ N) :
        ‖iteratedDeriv i (twistedSchwartzPhi r τ : ℝ → ℂ) x‖ ≤ K ^ i := by
      by_cases hl : (1 / 2 : ℝ) ≤ x
      · exact twistedPhi_derivative_budget r N hr τ i hi ⟨hl, hx.2⟩
      · have hz : iteratedDeriv i (twistedSchwartzPhi r τ : ℝ → ℂ) x = 0 := by
          by_contra hz
          exact hl ((twistedEuler_derivative_support r τ 0 i (subset_tsupport _ hz)).1)
        rw [hz, norm_zero]
        positivity
    apply (schwartzEuler_iterate_derivative_bound (twistedSchwartzPhi r τ) hK N x
      (by rw [abs_of_nonneg hx.1]; exact hx.2) hf e n (by omega)).trans
    calc
      _ ≤ ((N : ℝ) + 6) ^ N * K ^ N := by
        apply mul_le_mul
        · apply (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (show ((n + e + 6 : ℕ) : ℝ) ≤ (N : ℝ) + 6 by exact_mod_cast (show n + e + 6 ≤ N + 6 by omega)) e).trans
          exact pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) N; linarith) (by omega)
        · exact pow_le_pow_right₀ hK (by omega)
        · positivity
        · positivity
      _ = _ := (mul_pow _ _ _).symm
  have hz (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 5) :
      ‖iteratedDeriv n ((schwartzEuler^[e]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x‖ = 0 := by
    have he : iteratedDeriv n ((schwartzEuler^[e]) (twistedSchwartzPhi r τ) : ℝ → ℂ) x = 0 := by
      by_contra he
      have hs := twistedEuler_derivative_support r τ e n (subset_tsupport _ he)
      exact hx ⟨by linarith [hs.1], hs.2⟩
    rw [he, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _x in Icc (0 : ℝ) 5, (((N : ℝ) + 6) * K) ^ N :=
      setIntegral_mono_on (twistedEuler_derivative_integrable r τ e n).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hp
    _ = _ := by simp [eulerBudget, K, mul_pow, mul_assoc]

theorem twistedPhiFourier_log_weighted (r N : ℕ) (hr : N ≤ r + 1) (τ : ℝ)
    (e j : ℕ) (hej : e + j ≤ N) (a u : ℝ) :
    |a * Real.exp u| ^ j *
      ‖iteratedDeriv e (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi r τ) (a * Real.exp v)) u‖ ≤
        eulerBudget r N τ := by
  rw [schwartzEuler_log_fourier]
  exact (schwartz_fourier_weighted_bound _ j _).trans
    (twistedEuler_derivative_l1_budget r N hr τ e j hej)

end
end Erdos287.ClassicalDI.FirstPoisson
