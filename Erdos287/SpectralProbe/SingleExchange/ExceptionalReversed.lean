import Erdos287.SpectralProbe.ExchangeBudget.ExceptionalMellin

/-! The whole Mellin integral of the actual exceptional exchange spectrum. -/

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def reversedExceptionalExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) : ℂ :=
  levelFourierDensity s * ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    exceptionalPairing ((sourceLogTest Y hY).mellinTwist s) hY c.pos U I
      (spectralTwist a (s / 2)) (spectralTwist a (-s / 2)) hn0

def reversedExceptionalExchangeIntegral {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∫ s : ℝ, reversedExceptionalExchangeIntegrand hY L P U I a hn0 s

lemma stronglyMeasurable_reversedExceptionalExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    StronglyMeasurable (reversedExceptionalExchangeIntegrand hY L P U I a hn0) := by
  classical
  have ha : ∀ n ∈ I, Continuous (fun s : ℝ => spectralTwist a (s / 2) n) := by
    intro n _
    unfold spectralTwist
    fun_prop
  have hb : ∀ n ∈ I, Continuous (fun s : ℝ => spectralTwist a (-s / 2) n) := by
    intro n _
    unfold spectralTwist
    fun_prop
  unfold reversedExceptionalExchangeIntegrand
  apply levelFourierDensity_continuous.stronglyMeasurable.mul
  apply Finset.stronglyMeasurable_fun_sum
  intro c hc
  have hphase : Continuous (fun s : ℝ => levelMellinPhase Y L c s) := by
    unfold levelMellinPhase
    fun_prop
  exact hphase.stronglyMeasurable.mul (stronglyMeasurable_exceptionalPairing_mellinTwist
    (sourceLogTest Y hY) hY c.pos U I _ _ hn0 ha hb)

theorem norm_reversedExceptionalExchangeIntegrand_le {L P Y : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (s : ℝ) :
    ‖reversedExceptionalExchangeIntegrand hY L P U I a hn0 s‖ ≤
      ((10 : ℝ) ^ 18 * Real.exp 200 * (1 + Real.log (2 * Y)) *
        exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0) *
          ((1 + |s|) ^ 6 * ‖levelFourierDensity s‖) := by
  classical
  let S := exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0
  let B := Real.exp 200 * (1 + Real.log (2 * Y)) * 10000000000000000 * (1 + |s|) ^ 6
  let Ea : ℕ+ → ℝ := fun c => exceptionalSurfaceMass c.pos U Y I (spectralTwist a (s / 2)) hn0
  let Eb : ℕ+ → ℝ := fun c => exceptionalSurfaceMass c.pos U Y I (spectralTwist a (-s / 2)) hn0
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hC : 0 < P * Y / L := div_pos (mul_pos hP hY0) hL
  have hS : 0 ≤ S := exceptionalDyadicTwistSup_nonneg hC hP hY0 U hU I a hn0 hnP
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hEa (c : ℕ+) : 0 ≤ Ea c := exceptionalSurfaceMass_nonneg c.pos U hY0.le I _ hn0
  have hEb (c : ℕ+) : 0 ≤ Eb c := exceptionalSurfaceMass_nonneg c.pos U hY0.le I _ hn0
  have ha : (∑ c ∈ sourceExchangeLevels L P Y, Ea c) ≤ 18 * S :=
    exceptional_source_window_le_twistSup hL hP hY0 U hU I a hn0 hnP (s / 2)
  have hb : (∑ c ∈ sourceExchangeLevels L P Y, Eb c) ≤ 18 * S :=
    exceptional_source_window_le_twistSup hL hP hY0 U hU I a hn0 hnP (-s / 2)
  have hp (c : ℕ+) :
      ‖exceptionalPairing ((sourceLogTest Y hY).mellinTwist s) hY c.pos U I
        (spectralTwist a (s / 2)) (spectralTwist a (-s / 2)) hn0‖ ≤ B * (Ea c + Eb c) := by
    have hh := norm_exceptionalPairing_le_mass_mean ((sourceLogTest Y hY).mellinTwist s) hY c.pos U hU I
      (spectralTwist a (s / 2)) (spectralTwist a (-s / 2)) hn0
    have hD := sourceLogTest_twist_budget Y hY s
    apply hh.trans
    change _ ≤ B * (Ea c + Eb c)
    dsimp only [B, Ea, Eb]
    calc
      _ ≤ (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) *
          (10000000000000000 * (1 + |s|) ^ 6))) *
            (exceptionalSurfaceMass c.pos U Y I (spectralTwist a (s / 2)) hn0 +
              exceptionalSurfaceMass c.pos U Y I (spectralTwist a (-s / 2)) hn0) / 2 := by
        gcongr
        exact add_nonneg (hEa c) (hEb c)
      _ = _ := by ring
  have hsum : (∑ c ∈ sourceExchangeLevels L P Y,
      ‖exceptionalPairing ((sourceLogTest Y hY).mellinTwist s) hY c.pos U I
        (spectralTwist a (s / 2)) (spectralTwist a (-s / 2)) hn0‖) ≤ 36 * B * S := by
    calc
      _ ≤ ∑ c ∈ sourceExchangeLevels L P Y, B * (Ea c + Eb c) := Finset.sum_le_sum (fun c _ => hp c)
      _ = B * ((∑ c ∈ sourceExchangeLevels L P Y, Ea c) + ∑ c ∈ sourceExchangeLevels L P Y, Eb c) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ B * (18 * S + 18 * S) := mul_le_mul_of_nonneg_left (add_le_add ha hb) hB
      _ = _ := by ring
  unfold reversedExceptionalExchangeIntegrand
  rw [norm_mul]
  calc
    _ ≤ ‖levelFourierDensity s‖ * ∑ c ∈ sourceExchangeLevels L P Y,
        ‖levelMellinPhase Y L c s * exceptionalPairing ((sourceLogTest Y hY).mellinTwist s) hY c.pos U I
          (spectralTwist a (s / 2)) (spectralTwist a (-s / 2)) hn0‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ = ‖levelFourierDensity s‖ * ∑ c ∈ sourceExchangeLevels L P Y,
        ‖exceptionalPairing ((sourceLogTest Y hY).mellinTwist s) hY c.pos U I
          (spectralTwist a (s / 2)) (spectralTwist a (-s / 2)) hn0‖ := by
      simp only [norm_mul, levelMellinPhase_norm, one_mul]
    _ ≤ ‖levelFourierDensity s‖ * (36 * B * S) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ _ := by
      dsimp [B, S]
      have hbase : 0 ≤ Real.exp 200 * (1 + Real.log (2 * Y)) * S *
          ((1 + |s|) ^ 6 * ‖levelFourierDensity s‖) := by positivity
      dsimp only [S] at hbase
      nlinarith

theorem reversedExceptionalExchangeIntegrand_integrable {L P Y : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    Integrable (reversedExceptionalExchangeIntegrand hY L P U I a hn0) := by
  apply (levelFourierDensity_sixth_integrable.const_mul
    ((10 : ℝ) ^ 18 * Real.exp 200 * (1 + Real.log (2 * Y)) *
      exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0)).mono'
    (stronglyMeasurable_reversedExceptionalExchangeIntegrand hY L P U I a hn0).aestronglyMeasurable
  exact Eventually.of_forall (norm_reversedExceptionalExchangeIntegrand_le hL hP hY U hU I a hn0 hnP)

theorem integral_norm_reversedExceptionalExchangeIntegrand_le {L P Y : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ s : ℝ, ‖reversedExceptionalExchangeIntegrand hY L P U I a hn0 s‖) ≤
      Real.exp 500000 * (1 + Real.log (2 * Y)) *
        exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0 := by
  let S := exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0
  let B := (10 : ℝ) ^ 18 * Real.exp 200 * (1 + Real.log (2 * Y)) * S
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hC : 0 < P * Y / L := div_pos (mul_pos hP hY0) hL
  have hS : 0 ≤ S := exceptionalDyadicTwistSup_nonneg hC hP hY0 U hU I a hn0 hnP
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∫ s : ℝ, B * ((1 + |s|) ^ 6 * ‖levelFourierDensity s‖) :=
      integral_mono (reversedExceptionalExchangeIntegrand_integrable hL hP hY U hU I a hn0 hnP).norm
        (levelFourierDensity_sixth_integrable.const_mul B)
        (norm_reversedExceptionalExchangeIntegrand_le hL hP hY U hU I a hn0 hnP)
    _ = B * ∫ s : ℝ, (1 + |s|) ^ 6 * ‖levelFourierDensity s‖ := integral_const_mul _ _
    _ ≤ B * 1000000000000000000000000000000 :=
      mul_le_mul_of_nonneg_left levelFourierDensity_sixth_moment_le hB
    _ = ((10 : ℝ) ^ 48 * Real.exp 200) * (1 + Real.log (2 * Y)) * S := by dsimp [B]; ring
    _ ≤ _ := by gcongr; exact numerical_exceptional_exchange_coefficient

theorem norm_reversedExceptionalExchangeIntegral_le {L P Y : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖reversedExceptionalExchangeIntegral hY L P U I a hn0‖ ≤
      Real.exp 500000 * (1 + Real.log (2 * Y)) *
        exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0 :=
  (norm_integral_le_integral_norm _).trans (integral_norm_reversedExceptionalExchangeIntegrand_le hL hP hY U hU I a hn0 hnP)

end
end Erdos287.SpectralProbe.SingleExchange
