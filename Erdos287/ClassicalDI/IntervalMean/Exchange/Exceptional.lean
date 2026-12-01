import Erdos287.ClassicalDI.IntervalMean.Exchange.Pairing
import Erdos287.ClassicalDI.IntervalMean.Exchange.Levels
import Erdos287.ClassicalDI.Tests.DerivativeBudget
import Erdos287.ClassicalDI.Tests.LevelFourier

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma conj_spectralTwist_one (t : ℝ) :
    (fun n => conj (spectralTwist (fun _=>1) t n))=spectralTwist (fun _=>1) (-t) := by
  funext n
  simp only [spectralTwist,one_mul,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

lemma exceptionalPairing_norm_le_half_mass {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1/4 ≤ U)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n∈I,n≠0) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val∈exceptionalBand →
      ‖CorrectedBound.sameSignExceptionalProfile hN U g hY r‖ ≤ C*Y^(2*Real.sqrt (1/4-r.val))) :
    ‖exceptionalPairing g hY hN U I a b hn0‖ ≤
      (C/2)*(surfaceMass hN Y I a hn0+surfaceMass hN Y I b hn0) := by
  have hh := exceptionalPairing_norm_le hN U hU g hY I a b hn0 hC hpoint
  have ha := surfaceMass_nonneg hN (by linarith : 0 ≤ Y) I a hn0
  have hb := surfaceMass_nonneg hN (by linarith : 0 ≤ Y) I b hn0
  have ham : Real.sqrt (surfaceMass hN Y I a hn0)*Real.sqrt (surfaceMass hN Y I b hn0) ≤
      (surfaceMass hN Y I a hn0+surfaceMass hN Y I b hn0)/2 := by
    nlinarith [sq_nonneg (Real.sqrt (surfaceMass hN Y I a hn0)-Real.sqrt (surfaceMass hN Y I b hn0)),
      Real.sq_sqrt ha,Real.sq_sqrt hb]
  have h := mul_le_mul_of_nonneg_left ham hC
  exact hh.trans (by convert h using 1 <;> ring)

def exceptionalExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (hn0 : ∀ n∈I,n≠0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c∈sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    exceptionalPairing ((Tests.logTest Y hY).mellinTwist s) hY c.pos U I
      (fun n => conj (spectralTwist (fun _=>1) (-s/2) n))
      (fun n => conj (spectralTwist (fun _=>1) (s/2) n)) hn0

lemma half_twist_factor_le (s : ℝ) :
    (1+|s/2| * Real.log 2)^2 ≤ (1+|s|)^2 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
  have hl0 := Real.log_nonneg (by norm_num : (1 : ℝ)≤2)
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have hb : 1+|s|/2*Real.log 2 ≤ 1+|s| := by nlinarith [abs_nonneg s]
  exact pow_le_pow_left₀ (by positivity) hb 2

lemma norm_exceptionalExchangeIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (hU : 1/4 ≤ U) {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P)
    (hn0 : ∀ n∈I,n≠0) (s : ℝ) :
    ‖exceptionalExchangeIntegrand hY L P U I hn0 s‖ ≤
      (36*Real.exp 200*(1+Real.log (2*Y))*10000000000000000*
        exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)) *
          ((1+|s|)^8*‖Tests.levelFourierDensity s‖) := by
  classical
  have hY0 := zero_lt_one.trans_le hY
  let X := exchangeIntervalSup (P*Y/L) Y P hY0
  let C := 2*Real.exp 200*(1+Real.log (2*Y))*10000000000000000*(1+|s|)^6
  have hX : 0 ≤ X := exchangeIntervalSup_nonneg _ _ _ hY0
  have hlog : 0 ≤ 1+Real.log (2*Y) := by have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y); linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpair (c : ℕ+) :
      ‖exceptionalPairing ((Tests.logTest Y hY).mellinTwist s) hY c.pos U I
        (fun n => conj (spectralTwist (fun _=>1) (-s/2) n))
        (fun n => conj (spectralTwist (fun _=>1) (s/2) n)) hn0‖ ≤
      (C/2)*(surfaceMass c.pos Y I (spectralTwist (fun _=>1) (s/2)) hn0+
        surfaceMass c.pos Y I (spectralTwist (fun _=>1) (-s/2)) hn0) := by
    have hp := exceptionalPairing_norm_le_half_mass c.pos U hU
      ((Tests.logTest Y hY).mellinTwist s) hY I
      (fun n => conj (spectralTwist (fun _=>1) (-s/2) n))
      (fun n => conj (spectralTwist (fun _=>1) (s/2) n)) hn0 hC (fun r hr => ?_)
    · simpa only [conj_spectralTwist_one,neg_neg,neg_div] using hp
    · have h := CorrectedBound.sameSignExceptionalProfile_upper c.pos U
        ((Tests.logTest Y hY).mellinTwist s) hY r ⟨hr.1,hr.2.le⟩
      apply h.trans
      dsimp only [C]
      have hb := Tests.logTest_twist_budget Y hY s
      calc
        _ ≤ 2*(Real.exp 200*(1+Real.log (2*Y))*(10000000000000000*(1+|s|)^6))*
            Y^(2*Real.sqrt (1/4-r.val)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.exp_pos _).le hlog)) (by norm_num)
        _ = _ := by ring
  have hma := sum_sourceExchangeLevels_twist_le hL hP hY0 hI hIP (s/2) hn0
  have hmb := sum_sourceExchangeLevels_twist_le hL hP hY0 hI hIP (-s/2) hn0
  have hA : (∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist (fun _=>1) (s/2)) hn0) ≤
      18*(1+|s|)^2*X := hma.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (half_twist_factor_le s) (by norm_num)) hX)
  have hB : (∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist (fun _=>1) (-s/2)) hn0) ≤
      18*(1+|s|)^2*X := by
    have hh := half_twist_factor_le (-s)
    simp only [abs_neg] at hh
    exact hmb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hX)
  unfold exceptionalExchangeIntegrand
  rw [norm_mul]
  calc
    _ ≤ ‖Tests.levelFourierDensity s‖*∑ c∈sourceExchangeLevels L P Y,
        ‖levelMellinPhase Y L c s*exceptionalPairing ((Tests.logTest Y hY).mellinTwist s) hY c.pos U I
          (fun n => conj (spectralTwist (fun _=>1) (-s/2) n))
          (fun n => conj (spectralTwist (fun _=>1) (s/2) n)) hn0‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖Tests.levelFourierDensity s‖*∑ c∈sourceExchangeLevels L P Y,
        (C/2)*(surfaceMass c.pos Y I (spectralTwist (fun _=>1) (s/2)) hn0+
          surfaceMass c.pos Y I (spectralTwist (fun _=>1) (-s/2)) hn0) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro c hc
      simpa only [norm_mul,levelMellinPhase_norm,one_mul] using hpair c
    _ = ‖Tests.levelFourierDensity s‖*((C/2)*
        ((∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist (fun _=>1) (s/2)) hn0)+
          ∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist (fun _=>1) (-s/2)) hn0)) := by
      simp only [Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    _ ≤ ‖Tests.levelFourierDensity s‖*((C/2)*(18*(1+|s|)^2*X+18*(1+|s|)^2*X)) := by
      gcongr
    _ = _ := by
      dsimp [C,X]
      rw [show (8 : ℕ)=6+2 by norm_num,pow_add]
      ring

end
end Erdos287.ClassicalDI.IntervalMean
