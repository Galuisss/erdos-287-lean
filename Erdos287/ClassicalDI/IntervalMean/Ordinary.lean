import Erdos287.SpectralProbe.ExchangeBudget.Signed
import Erdos287.ClassicalDI.IntervalMean.LevelBudget
import Erdos287.ClassicalDI.Tests.LevelSixth

/-! The signed regular-minus-holomorphic error in the actual same-sign trace. -/

namespace Erdos287.ClassicalDI.IntervalMean.Ordinary

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform
open SpectralProbe ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def spectralError {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  exact regularPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 -
    holomorphicPairing g (N : ℕ) I a b

lemma norm_spectralError_le {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) {P A : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hA : 0 ≤ A) (ha : coefficientMass I a = A) (hb : coefficientMass I b = A) :
    ‖spectralError g hY N U I a b (fun n hnI => (hn n hnI).ne')‖ ≤
      2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / (N : ℕ)) * A := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  have hN0 : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have hl : 1 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have he : (400 : ℝ) ≤ Real.exp 301200 := by linarith [Real.add_one_le_exp (301200 : ℝ)]
  have hh := norm_holomorphicPairing_le g (N : ℕ) I a b hP hn hnP hA ha hb
  have hr := norm_regularPairing_le g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n))
    hP (fun n hnI => (hn n hnI).ne') hnP hA
    ((coefficientMass_conj I a).trans ha) ((coefficientMass_conj I b).trans hb)
  have hD := derivativeBudget_nonneg g
  change ‖regularPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) _ -
    holomorphicPairing g (N : ℕ) I a b‖ ≤ _
  apply (norm_sub_le _ _).trans
  apply (add_le_add hr hh).trans
  have hb : 400 * derivativeBudget g * (1 + P / (N : ℕ)) * A ≤
      Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / (N : ℕ)) * A := by
    gcongr
    exact he.trans (le_mul_of_one_le_right (Real.exp_pos _).le hl)
  linarith


def sourceSpectralError {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    spectralError (Tests.logTest Y hY) hY l U I a a hn0

def exchangeSpectralIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    spectralError ((Tests.logTest Y hY).mellinTwist s) hY c U I
      (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) hn0

def exchangeSpectralError {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∫ s : ℝ, exchangeSpectralIntegrand hY L P U I a hn0 s

lemma norm_sourceSpectralError_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖sourceSpectralError hY L U I a (fun n hnI => (hn n hnI).ne')‖ ≤
      1000000000000000 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
        (L + P) * coefficientMass I a := by
  classical
  let A := coefficientMass I a
  let B := 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 * A
  have hA : 0 ≤ A := coefficientMass_nonneg I a
  have hl : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (l : ℕ+) :
      ‖spectralError (Tests.logTest Y hY) hY l U I a a (fun n hnI => (hn n hnI).ne')‖ ≤
        B * (1 + P / (l : ℝ)) := by
    have hh := norm_spectralError_le (Tests.logTest Y hY) hY l U I a a hP hn hnP hA rfl rfl
    have hD := Tests.logTest_derivativeBudget Y hY
    have hl0 : (0 : ℝ) < l := by exact_mod_cast l.pos
    apply hh.trans
    change _ ≤ B * (1 + P / (l : ℕ))
    dsimp [B]
    calc
      _ ≤ 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
          (1 + P / (l : ℕ)) * A := by gcongr
      _ = _ := by ring
  unfold sourceSpectralError
  calc
    _ ≤ ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        ‖Tests.levelWeight (Real.log ((l : ℝ) / L)) *
          spectralError (Tests.logTest Y hY) hY l U I a a _‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        B * (‖Tests.levelWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ))) := by
      apply Finset.sum_le_sum
      intro l hlI
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hp l) (norm_nonneg _)).trans_eq (by ring)
    _ = B * ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        ‖Tests.levelWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ B * (27 * (L + P)) := mul_le_mul_of_nonneg_left (source_level_factor_sum_le hL hP.le) hB
    _ ≤ _ := by
      have hbase : 0 ≤ Real.exp 301200 * (1 + Real.log (2 * Y)) * (L + P) * A := by positivity
      dsimp [B, A] at *
      nlinarith

lemma stronglyMeasurable_exchangeSpectralIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    StronglyMeasurable (exchangeSpectralIntegrand hY L P U I a hn0) := by
  classical
  have ha : ∀ n ∈ I, Continuous (fun s : ℝ => spectralTwist a (-s / 2) n) := by
    intro n _
    unfold spectralTwist
    fun_prop
  have hb : ∀ n ∈ I, Continuous (fun s : ℝ => spectralTwist a (s / 2) n) := by
    intro n _
    unfold spectralTwist
    fun_prop
  unfold exchangeSpectralIntegrand
  apply Tests.levelFourierDensity_continuous.stronglyMeasurable.mul
  apply Finset.stronglyMeasurable_fun_sum
  intro c hc
  have hphase : Continuous (fun s : ℝ => levelMellinPhase Y L c s) := by
    unfold levelMellinPhase
    fun_prop
  apply hphase.stronglyMeasurable.mul
  letI : NeZero (c : ℕ) := ⟨c.pos.ne'⟩
  exact (stronglyMeasurable_regularPairing_mellinTwist (Tests.logTest Y hY) hY c.pos U I
    _ _ hn0 (fun n hn => Complex.continuous_conj.comp (ha n hn))
      (fun n hn => Complex.continuous_conj.comp (hb n hn))).sub
    ((measurable_holomorphicPairing_mellinTwist (Tests.logTest Y hY)
      (c : ℕ) I _ _ ha hb).stronglyMeasurable)

lemma norm_exchangeSpectralIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (s : ℝ) :
    ‖exchangeSpectralIntegrand hY L P U I a (fun n hnI => (hn n hnI).ne') s‖ ≤
      (10000000000000000000000 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
        (P * Y / L + P) * coefficientMass I a) * ((1 + |s|) ^ 6 * ‖Tests.levelFourierDensity s‖) := by
  classical
  let A := coefficientMass I a
  let B := 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
    10000000000000000 * (1 + |s|) ^ 6 * A
  have hA : 0 ≤ A := coefficientMass_nonneg I a
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hl : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (c : ℕ+) : ‖spectralError ((Tests.logTest Y hY).mellinTwist s) hY c U I
      (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) (fun n hnI => (hn n hnI).ne')‖ ≤
        B * (1 + P / (c : ℝ)) := by
    have hh := norm_spectralError_le ((Tests.logTest Y hY).mellinTwist s) hY c U I
      (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) hP hn hnP hA
      (coefficientMass_twist I a _) (coefficientMass_twist I a _)
    have hD := Tests.logTest_twist_budget Y hY s
    have hc0 : (0 : ℝ) < c := by exact_mod_cast c.pos
    apply hh.trans
    change _ ≤ B * (1 + P / (c : ℕ))
    dsimp [B]
    calc
      _ ≤ 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
          (10000000000000000 * (1 + |s|) ^ 6) * (1 + P / (c : ℕ)) * A := by gcongr
      _ = _ := by ring
  unfold exchangeSpectralIntegrand
  rw [norm_mul]
  calc
    _ ≤ ‖Tests.levelFourierDensity s‖ * ∑ c ∈ sourceExchangeLevels L P Y,
        ‖levelMellinPhase Y L c s * spectralError ((Tests.logTest Y hY).mellinTwist s) hY c U I
          (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) _‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖Tests.levelFourierDensity s‖ * ∑ c ∈ sourceExchangeLevels L P Y, B * (1 + P / (c : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro c hc
      simpa only [norm_mul, levelMellinPhase_norm, one_mul] using hp c
    _ = ‖Tests.levelFourierDensity s‖ * (B * ∑ c ∈ sourceExchangeLevels L P Y, (1 + P / (c : ℝ))) := by
      simp only [Finset.mul_sum]
    _ ≤ ‖Tests.levelFourierDensity s‖ * (B * (100000 * (P * Y / L + P))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (exchange_level_factor_sum_le hL hP hY0) hB) (norm_nonneg _)
    _ ≤ _ := by
      dsimp [B, A]
      have hbase : 0 ≤ Real.exp 301200 * (1 + Real.log (2 * Y)) *
          (P * Y / L + P) * coefficientMass I a * ((1 + |s|) ^ 6 * ‖Tests.levelFourierDensity s‖) := by positivity
      nlinarith

theorem exchangeSpectralIntegrand_integrable {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    Integrable (exchangeSpectralIntegrand hY L P U I a (fun n hnI => (hn n hnI).ne')) := by
  apply (Tests.levelFourierDensity_sixth_integrable.const_mul
    (10000000000000000000000 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
      (P * Y / L + P) * coefficientMass I a)).mono'
    (stronglyMeasurable_exchangeSpectralIntegrand hY L P U I a _).aestronglyMeasurable
  exact Eventually.of_forall (norm_exchangeSpectralIntegrand_le hL hP hY U I a hn hnP)

theorem integral_norm_exchangeSpectralIntegrand_le {L P Y : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ s : ℝ, ‖exchangeSpectralIntegrand hY L P U I a (fun n hnI => (hn n hnI).ne') s‖) ≤
      10000000000000000000000000000000000000000000000000000 * Real.exp 301200 *
        (1 + Real.log (2 * Y)) * (P * Y / L + P) * coefficientMass I a := by
  let B := 10000000000000000000000 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
    (P * Y / L + P) * coefficientMass I a
  have hl : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; exact mul_nonneg (by positivity) (coefficientMass_nonneg I a)
  calc
    _ ≤ ∫ s : ℝ, B * ((1 + |s|) ^ 6 * ‖Tests.levelFourierDensity s‖) :=
      integral_mono (exchangeSpectralIntegrand_integrable hL hP hY U I a hn hnP).norm
        (Tests.levelFourierDensity_sixth_integrable.const_mul B)
        (norm_exchangeSpectralIntegrand_le hL hP hY U I a hn hnP)
    _ = B * ∫ s : ℝ, (1 + |s|) ^ 6 * ‖Tests.levelFourierDensity s‖ := integral_const_mul _ _
    _ ≤ B * 1000000000000000000000000000000 :=
      mul_le_mul_of_nonneg_left Tests.levelFourierDensity_sixth_moment_le hB
    _ = _ := by dsimp [B]; ring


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
end Erdos287.ClassicalDI.IntervalMean.Ordinary
