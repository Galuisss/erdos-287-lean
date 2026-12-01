import Erdos287.RootDistributionReduction.PoissonPlaneMellin
import Erdos287.RootDistributionReduction.PlaneFourierWeight

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set Finset
open scoped SchwartzMap FourierTransform ContDiff

def poissonBumpLogTest (r : ℕ) (Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) :
    BesselTransform.LogTest Y where
  profile u := DICutoff.schwartzPhi r (u + (Real.log Y + 2))
  smooth := ((DICutoff.schwartzPhi r).smooth ⊤).comp (contDiff_id.add contDiff_const)
  compact := ((DICutoff.phi_hasCompactSupport r).comp_left Complex.ofReal_zero).comp_homeomorph
    (Homeomorph.addRight (Real.log Y + 2))
  window u hu := by
    have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 3).trans_le hY
    have hn : DICutoff.phi r (u + (Real.log Y + 2)) ≠ 0 := by
      intro hz
      exact hu (by simp only [DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
    have hs := DICutoff.support_phi_subset r hn
    have hyexp : Y * Real.exp u = Real.exp (u + Real.log Y) := by
      rw [Real.exp_add, Real.exp_log hY0]
      ring
    have he : Y * Real.exp u ≤ Real.exp 3 := by
      rw [hyexp]
      exact Real.exp_le_exp.mpr (by linarith [hs.2])
    refine ⟨?_, he.trans (Real.exp_le_exp.mpr (by norm_num)), ?_⟩
    · rw [hyexp]
      exact Real.exp_le_exp.mpr (by linarith [hs.1])
    · have hh := mul_le_mul_of_nonneg_right hY (Real.exp_nonneg u)
      have hh' : 100 * Real.exp 3 * Real.exp u ≤ Real.exp 3 := hh.trans he
      nlinarith only [hh', Real.exp_pos (3 : ℝ)]

theorem poissonBumpLogTest_physical (r : ℕ) (Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    {x : ℝ} (hx : 0 < x) (hX : 1 ≤ Y * x ∧ Y * x ≤ Real.exp 2) :
    (poissonBumpLogTest r Y hY).physical x = 1 := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 3).trans_le hY
  have hl : 0 ≤ Real.log (Y * x) ∧ Real.log (Y * x) ≤ 2 := by
    refine ⟨Real.log_nonneg hX.1, ?_⟩
    have hh := Real.log_le_log (by positivity) hX.2
    rwa [Real.log_exp] at hh
  have he : Real.log x + (Real.log Y + 2) = Real.log (Y * x) + 2 := by
    rw [Real.log_mul hY0.ne' hx.ne']
    ring
  have hb : DICutoff.phi r (Real.log x + (Real.log Y + 2)) = 1 := by
    rw [he]
    exact DICutoff.phi_eq_one ⟨by linarith [hl.1], by linarith [hl.2]⟩
  simp only [BesselTransform.LogTest.physical, ite_eq_left hx, poissonBumpLogTest,
    DICutoff.schwartzPhi_apply, hb, Complex.ofReal_one]

theorem poissonBumpLogTest_mellin_physical (r : ℕ) (Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    {x : ℝ} (hx : 0 < x) (hX : 1 ≤ Y * x ∧ Y * x ≤ Real.exp 2) (s : ℝ) :
    ((poissonBumpLogTest r Y hY).mellinTwist (-2 * Real.pi * s)).physical x =
      geometricMellinPhase s (Y * x) := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 3).trans_le hY
  rw [BesselTransform.LogTest.mellinTwist_physical _ _ hY0 hx,
    poissonBumpLogTest_physical r Y hY hx hX, mul_one]
  unfold geometricMellinPhase
  congr 1
  push_cast
  ring

/-- A single fixed source bump and independent unit phases separate all
three variables of the original Poisson cutoff on the actual rectangle. -/
theorem poissonPlane_source_mellin_inverse (r : ℕ) (Y a : ℝ)
    (hY : 100 * Real.exp 3 ≤ Y) {x U V : ℝ} (hx : 0 < x)
    (hX : 1 ≤ Y * x ∧ Y * x ≤ Real.exp 2) (hU : U ∈ Icc (1 : ℝ) 2) (hV : V ∈ Icc (1 : ℝ) 2) :
    𝓕 (DICutoff.schwartzPhi r) (a * x * Real.exp ((Real.log U - Real.log V) / 2)) =
      ∫ ξ : ℂ, geometricMellinPhase ξ.im U * geometricMellinPhase (-ξ.im) V *
        poissonPlaneDensity r (a / Y) ξ *
          ((poissonBumpLogTest r Y hY).mellinTwist (-2 * Real.pi * ξ.re)).physical x := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 3).trans_le hY
  have hi := poissonPlane_mellin_inverse r (a / Y) hX hU hV
  have he : a / Y * (Y * x) = a * x := by field_simp
  rw [he] at hi
  apply hi.trans
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [poissonBumpLogTest_mellin_physical r Y hY hx hX]
    ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem poissonBumpLogTest_derivativeBudget_M26 {N Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hY : 100 * Real.exp 3 ≤ Y) :
    BesselTransform.derivativeBudget (poissonBumpLogTest DICutoff.order Y hY) ≤
      N ^ (2 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hlarge := fixed_large_log_derivative_constant_M26 hN
  have hi (j : ℕ) (hj : j ∈ range 7) :
      (∫ u : ℝ, ‖iteratedDeriv j (poissonBumpLogTest DICutoff.order Y hY).profile u‖) ≤ 5 * N ^ DITail.omega := by
    have hj6 : j ≤ 6 := by have hh := mem_range.mp hj; omega
    change (∫ u : ℝ, ‖iteratedDeriv j (fun u ↦ DICutoff.schwartzPhi DICutoff.order (u + (Real.log Y + 2))) u‖) ≤ _
    rw [iteratedDeriv_comp_add_const]
    change (∫ u : ℝ, (fun t ↦ ‖iteratedDeriv j (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ) t‖)
      (u + (Real.log Y + 2))) ≤ _
    rw [integral_add_right_eq_self (fun t : ℝ ↦
      ‖iteratedDeriv j (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ) t‖) (Real.log Y + 2)]
    apply (DICutoff.schwartzPhi_derivative_l1_bound DICutoff.order j
      (hj6.trans (by norm_num [DICutoff.order]))).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 5)
    exact ((pow_le_pow_right₀ (by norm_num [DICutoff.order] : (1 : ℝ) ≤ 16 * (DICutoff.order + 1 : ℝ)) hj6).trans
      (by norm_num [DICutoff.order] : (16 * (DICutoff.order + 1 : ℝ)) ^ (6 : ℕ) ≤ 10 ^ 200)).trans hlarge
  unfold BesselTransform.derivativeBudget
  apply (sum_le_sum hi).trans
  simp only [sum_const, card_range, nsmul_eq_mul]
  have hc : (35 : ℝ) ≤ N ^ DITail.omega := (by norm_num : (35 : ℝ) ≤ 10 ^ 200).trans hlarge
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ N ^ DITail.omega by positivity)
  have he : N ^ DITail.omega * N ^ DITail.omega = N ^ (2 * DITail.omega) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  rw [← he]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hm]

theorem poissonBumpLogTest_mellin_budget_M26 {N Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hY : 100 * Real.exp 3 ≤ Y) (s : ℝ) :
    BesselTransform.derivativeBudget
      ((poissonBumpLogTest DICutoff.order Y hY).mellinTwist (-2 * Real.pi * s)) ≤
        N ^ (4 * DITail.omega) * (1 + |s|) ^ (6 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hb := poissonBumpLogTest_derivativeBudget_M26 hN hY
  have hg := BesselTransform.derivativeBudget_nonneg (poissonBumpLogTest DICutoff.order Y hY)
  have hp : (1 + |-2 * Real.pi * s|) ^ (6 : ℕ) ≤ 8 ^ (6 : ℕ) * (1 + |s|) ^ (6 : ℕ) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg Real.pi_nonneg]
    norm_num
    nlinarith only [Real.pi_lt_four, abs_nonneg s,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg s)]
  have hc : (448 : ℝ) * 8 ^ (6 : ℕ) ≤ N ^ (2 * DITail.omega) := by
    apply (by norm_num : (448 : ℝ) * 8 ^ (6 : ℕ) ≤ 10 ^ 200).trans
    exact (fixed_large_log_derivative_constant_M26 hN).trans
      (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [DITail.omega]))
  apply (BesselTransform.derivativeBudget_mellinTwist _ _).trans
  calc
    _ ≤ 448 * (8 ^ (6 : ℕ) * (1 + |s|) ^ (6 : ℕ)) * N ^ (2 * DITail.omega) := by gcongr
    _ = (448 * 8 ^ (6 : ℕ)) * N ^ (2 * DITail.omega) * (1 + |s|) ^ (6 : ℕ) := by ring
    _ ≤ (N ^ (2 * DITail.omega) * N ^ (2 * DITail.omega)) * (1 + |s|) ^ (6 : ℕ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; congr 1; ring

end

end Erdos287.PairPrimeMoment
