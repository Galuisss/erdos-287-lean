import Erdos287.ClassicalDI.IntervalMean.SourceLevelExchange

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial BesselTransform
open SpectralProbe Tests
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def physicalBilinear {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (N : ℕ+) (I : Finset ℤ)
    (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ n : I, ∑ m : I, star (a m) * b n * ordinaryPhysicalGeometricSum (N : ℕ)
    (hn0 n n.property) (hn0 m m.property) (div_pos (Real.exp_pos (-10)) hY) g.physical

def sourceGeometry {Y : ℝ} (hY : 1 ≤ Y) (L : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    physicalBilinear (Tests.logTest Y hY) (zero_lt_one.trans_le hY) l I a a hn0

def geometryExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    physicalBilinear ((Tests.logTest Y hY).mellinTwist s) (zero_lt_one.trans_le hY) c I
      (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) hn0

lemma physical_geometric_mellin_term_integrable {Y L : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (hL : 0 < L) (c : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (a b : ℤ → ℂ) :
    Integrable (fun s : ℝ => Tests.levelFourierDensity s * levelMellinPhase Y L c s *
      star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
        ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne' (div_pos (Real.exp_pos (-10)) hY)
          (g.mellinTwist s).physical) := by
  classical
  let hd := div_pos (Real.exp_pos (-10)) hY
  let S := physicalLevelMultipliers c hn.ne' hm.ne' hd
  have hp (k : ℕ+) : (0 : ℝ) < k := by exact_mod_cast k.pos
  have hi (l : ℕ+) : Integrable (fun s : ℝ => levelKloostermanCoefficient l c n m *
      (Tests.levelFourierDensity s * levelMellinPhase Y L c s *
        star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
          (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))))) :=
    (geometric_level_mellin_integrable g hY hL (hp l) (hp c) hn hm a b).const_mul _
  apply (integrable_finsetSum S (fun l hl => hi l)).congr
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [← ordinaryPhysicalGeometricSum_eq_multipliers c hn hm hd (g.mellinTwist s).physical]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem geometryExchangeIntegrand_integrable {L P Y : ℝ} (hL : 0 < L) (hY : 1 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n) :
    Integrable (geometryExchangeIntegrand hY L P I a (fun n hnI => (hn n hnI).ne')) := by
  classical
  have hi (c : ℕ+) (n m : I) := physical_geometric_mellin_term_integrable
    (Tests.logTest Y hY) (zero_lt_one.trans_le hY) hL c (hn n n.property) (hn m m.property) a a
  apply (integrable_finsetSum (sourceExchangeLevels L P Y) (fun c hc =>
    integrable_finsetSum Finset.univ (fun n hnI => integrable_finsetSum Finset.univ (fun m hmI => hi c n m)))).congr
  apply Eventually.of_forall
  intro s
  simp only [geometryExchangeIntegrand, physicalBilinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro n hnI
  apply Finset.sum_congr rfl
  intro m hmI
  ring

theorem sourceGeometry_eq_mellin {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnPlo : ∀ n ∈ I, P ≤ (n : ℝ)) (hnPhi : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    sourceGeometry hY L I a (fun n hnI => (hn n hnI).ne') =
      ∫ s : ℝ, geometryExchangeIntegrand hY L P I a (fun n hnI => (hn n hnI).ne') s := by
  classical
  let hn0 : ∀ n ∈ I, n ≠ 0 := fun n hnI => (hn n hnI).ne'
  have hi (n m : I) : Integrable (fun s : ℝ => Tests.levelFourierDensity s *
      ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
        star (spectralTwist a (-s / 2) m) * spectralTwist a (s / 2) n *
          ordinaryPhysicalGeometricSum (c : ℕ) (hn0 n n.property) (hn0 m m.property)
            (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) ((Tests.logTest Y hY).mellinTwist s).physical) := by
    apply (integrable_finsetSum (sourceExchangeLevels L P Y) (fun c hc =>
      physical_geometric_mellin_term_integrable (Tests.logTest Y hY) (zero_lt_one.trans_le hY) hL c
        (hn n n.property) (hn m m.property) a a)).congr
    apply Eventually.of_forall
    intro s
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    ring
  have he (n m : I) := source_level_geometric_exchange hY hL hP (hn n n.property) (hn m m.property)
    (hnPlo n n.property) (hnPhi n n.property) (hnPlo m m.property) (hnPhi m m.property) a a
  calc
    _ = ∑ n : I, ∑ m : I, ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        star (a m) * a n * (Tests.levelWeight (Real.log ((l : ℝ) / L)) *
          ordinaryPhysicalGeometricSum (l : ℕ) (hn0 n n.property) (hn0 m m.property)
            (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) (Tests.logTest Y hY).physical) := by
      unfold sourceGeometry physicalBilinear
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hnI
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hmI
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ n : I, ∑ m : I, ∫ s : ℝ, Tests.levelFourierDensity s *
        ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
          star (spectralTwist a (-s / 2) m) * spectralTwist a (s / 2) n *
            ordinaryPhysicalGeometricSum (c : ℕ) (hn0 n n.property) (hn0 m m.property)
              (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) ((Tests.logTest Y hY).mellinTwist s).physical := by
      exact Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => he n m))
    _ = ∫ s : ℝ, ∑ n : I, ∑ m : I, Tests.levelFourierDensity s *
        ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
          star (spectralTwist a (-s / 2) m) * spectralTwist a (s / 2) n *
            ordinaryPhysicalGeometricSum (c : ℕ) (hn0 n n.property) (hn0 m m.property)
              (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) ((Tests.logTest Y hY).mellinTwist s).physical := by
      rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hi n m))]
      apply Finset.sum_congr rfl
      intro n hnI
      exact (integral_finsetSum _ (fun m _ => hi n m)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      unfold geometryExchangeIntegrand physicalBilinear
      simp only [Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext n
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro n hnI
      apply Finset.sum_congr rfl
      intro m hmI
      ring

end
end Erdos287.ClassicalDI.IntervalMean
