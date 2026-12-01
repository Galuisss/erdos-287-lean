import Erdos287.SpectralProbe.ExchangeBudget.Aggregation

namespace Erdos287.SpectralProbe.ExchangeBudget

noncomputable section

open MeasureTheory BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma numerical_exchange_coefficient :
    (2 * (10 : ℝ) ^ 52) * Real.exp 301200 ≤ Real.exp 500000 := by
  have hp : (2 : ℝ) ^ 200 ≤ Real.exp 200 := by
    calc
      _ ≤ (Real.exp 1) ^ 200 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 200
      _ = Real.exp 200 := by rw [← Real.exp_nat_mul]; norm_num
  have hn : (2 * (10 : ℝ) ^ 52) ≤ (2 : ℝ) ^ 200 := by norm_num
  calc
    _ ≤ Real.exp 200 * Real.exp 301200 := mul_le_mul_of_nonneg_right (hn.trans hp) (Real.exp_pos _).le
    _ = Real.exp 301400 := by rw [← Real.exp_add]; norm_num
    _ ≤ Real.exp 500000 := Real.exp_le_exp.mpr (by norm_num)

/-- Both actual nonexceptional spectra in one modulus exchange, with the entire Mellin frequency
integral paid. The regular term is the original CFC pairing; the holomorphic term uses all native
Hilbert basis vectors in every even weight, including weight two. -/
theorem source_and_exchange_spectral_budget {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖sourceSpectralError hY L U I a (fun n hnI => (hn n hnI).ne')‖ +
      (∫ s : ℝ, ‖exchangeSpectralIntegrand hY L P U I a (fun n hnI => (hn n hnI).ne') s‖) ≤
        Real.exp 500000 * (1 + Real.log (2 * Y)) * (L + P + P * Y / L) * coefficientMass I a := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hC : 0 < P * Y / L := div_pos (mul_pos hP hY0) hL
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hA := coefficientMass_nonneg I a
  have ho := norm_sourceSpectralError_le hL hP hY U I a hn hnP
  have he := integral_norm_exchangeSpectralIntegrand_le hL hP hY U I a hn hnP
  have hLp : L + P ≤ L + P + P * Y / L := by linarith
  have hCp : P * Y / L + P ≤ L + P + P * Y / L := by linarith
  have hn : (1000000000000000 : ℝ) ≤ (10 : ℝ) ^ 52 := by norm_num
  calc
    _ ≤ 1000000000000000 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
        (L + P) * coefficientMass I a +
      (10 : ℝ) ^ 52 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
        (P * Y / L + P) * coefficientMass I a := by convert add_le_add ho he using 1 <;> norm_num
    _ ≤ (10 : ℝ) ^ 52 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
        (L + P + P * Y / L) * coefficientMass I a +
      (10 : ℝ) ^ 52 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
        (L + P + P * Y / L) * coefficientMass I a := by gcongr
    _ = ((2 * (10 : ℝ) ^ 52) * Real.exp 301200) * (1 + Real.log (2 * Y)) *
        (L + P + P * Y / L) * coefficientMass I a := by ring
    _ ≤ _ := by gcongr; exact numerical_exchange_coefficient

theorem norm_exchangeSpectralError_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖sourceSpectralError hY L U I a (fun n hnI => (hn n hnI).ne') -
      exchangeSpectralError hY L P U I a (fun n hnI => (hn n hnI).ne')‖ ≤
        Real.exp 500000 * (1 + Real.log (2 * Y)) * (L + P + P * Y / L) * coefficientMass I a := by
  apply (norm_sub_le _ _).trans
  apply (add_le_add_right (norm_integral_le_integral_norm _) _).trans
  exact source_and_exchange_spectral_budget hL hP hY U I a hn hnP

end
end Erdos287.SpectralProbe.ExchangeBudget
