import Erdos287.SpectralProbe.LevelGeometricExchange
import Erdos287.SpectralProbe.LevelWeightSupport
import Erdos287.SpectralProbe.PositiveLevels
import Erdos287.SpectralProbe.LevelWindowStrict

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial BesselTransform
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def sourceExchangeLevels (L P Y : ℝ) : Finset ℕ+ := by
  classical
  exact (positiveLevelRange ⌊100000 * (P * Y / L)⌋₊).filter (fun c ↦ P * Y / L < (c : ℝ))

theorem mem_sourceExchangeLevels (L P Y : ℝ) (c : ℕ+) :
    c ∈ sourceExchangeLevels L P Y ↔ P * Y / L < (c : ℝ) ∧ (c : ℝ) ≤ 100000 * (P * Y / L) := by
  classical
  simp only [sourceExchangeLevels, Finset.mem_filter, mem_positiveLevelRange_floor]
  exact and_comm

theorem physicalLevelMultipliers_symm (c l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    {d : ℝ} (hd : 0 < d) :
    l ∈ physicalLevelMultipliers c hn.ne' hm.ne' hd ↔
      c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd := by
  rw [mem_physicalLevelMultipliers_iff c l hn hm hd, mem_physicalLevelMultipliers_iff l c hn hm hd]
  rw [mul_comm (l : ℝ) (c : ℝ)]

theorem source_level_geometric_exchange {Y L P : ℝ} (hY : 1 ≤ Y) (hL : 0 < L) (hP : 0 < P)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    (hnP : P ≤ (n : ℝ)) (hnP' : (n : ℝ) ≤ 2 * P)
    (hmP : P ≤ (m : ℝ)) (hmP' : (m : ℝ) ≤ 2 * P) (a b : ℤ → ℂ) :
    (∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, star (a m) * b n *
      (levelLogWeight (Real.log ((l : ℝ) / L)) *
        ordinaryPhysicalGeometricSum (l : ℕ) hn.ne' hm.ne'
          (div_pos (Real.exp_pos (-10)) (lt_of_lt_of_le zero_lt_one hY)) (sourceLogTest Y hY).physical)) =
      ∫ s : ℝ, levelFourierDensity s *
        ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
          star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
            ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne'
              (div_pos (Real.exp_pos (-10)) (lt_of_lt_of_le zero_lt_one hY))
              ((sourceLogTest Y hY).mellinTwist s).physical := by
  classical
  let hY0 := lt_of_lt_of_le zero_lt_one hY
  let hd := div_pos (Real.exp_pos (-10)) hY0
  let g := sourceLogTest Y hY
  let R := positiveLevelRange ⌊9 * L⌋₊
  let T := sourceExchangeLevels L P Y
  let S := exchangeLevelMultipliers T hn.ne' hm.ne' hd
  let x : ℕ+ → ℕ+ → ℝ := fun l c ↦
    4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))
  let F : ℕ+ → ℕ+ → ℂ := fun l c ↦ levelKloostermanCoefficient l c n m *
    (star (a m) * b n * (levelLogWeight (Real.log ((l : ℝ) / L)) * g.physical (x l c)))
  have hp (l : ℕ+) : (0 : ℝ) < l := by exact_mod_cast l.pos
  have hnonzero (l c : ℕ+) (hf : F l c ≠ 0) :
      levelLogWeight (Real.log ((l : ℝ) / L)) ≠ 0 ∧ g.physical (x l c) ≠ 0 := by
    constructor <;> intro hh <;> exact hf (by simp only [F, hh, zero_mul, mul_zero])
  have hR (l c : ℕ+) (hf : F l c ≠ 0) : l ∈ R := by
    apply (mem_positiveLevelRange_floor (9 * L) l).mpr
    exact (levelLogWeight_level_support hL (hp l) (hnonzero l c hf).1).2
  have hT (l c : ℕ+) (hf : F l c ≠ 0) : c ∈ T := by
    have hh := hnonzero l c hf
    have hφ : BesselOrder.phi Y (x l c) ≠ 0 := by
      intro he
      apply hh.2
      simp only [g, sourceLogTest_physical, he, Complex.ofReal_zero]
    apply (mem_sourceExchangeLevels L P Y c).mpr
    exact ⟨source_geometric_modulus_lower_strict hL (hp l) (hp c) hP hY0 hnP hmP hh.1 hφ,
      (source_geometric_modulus_window hL (hp l) (hp c) hP hY0 hnP hnP' hmP hmP' hh.1 hφ).2⟩
  have hphys (l c : ℕ+) (hf : F l c ≠ 0) : l ∈ physicalLevelMultipliers c hn.ne' hm.ne' hd := by
    apply (mem_physicalLevelMultipliers_iff c l hn hm hd).mpr
    exact (logTest_physical_support g hY0 (hnonzero l c hf).2).1
  have hS (c : ℕ+) (hc : c ∈ T) (l : ℕ+) (hf : F l c ≠ 0) : l ∈ S :=
    Finset.mem_biUnion.mpr ⟨c, hc, hphys l c hf⟩
  have hrow (l : ℕ+) : star (a m) * b n *
      (levelLogWeight (Real.log ((l : ℝ) / L)) *
        ordinaryPhysicalGeometricSum (l : ℕ) hn.ne' hm.ne' hd g.physical) =
      ∑ c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd, F l c := by
    rw [← ordinaryPhysicalGeometricSum_eq_multipliers l hn hm hd g.physical,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [levelKloostermanCoefficient_comm c l n m]
    dsimp only [F, x]
    rw [mul_comm (c : ℝ) (l : ℝ)]
    ring
  calc
    _ = ∑ l ∈ R, ∑ c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd, F l c :=
      Finset.sum_congr rfl (fun l hl ↦ hrow l)
    _ = ∑ l ∈ R, ∑ c ∈ T, F l c := by
      apply Finset.sum_congr rfl
      intro l hl
      apply sum_eq_sum_of_nonzero_support
      · intro c hc hf
        exact hT l c hf
      · intro c hc hf
        exact (physicalLevelMultipliers_symm c l hn hm hd).mp (hphys l c hf)
    _ = ∑ c ∈ T, ∑ l ∈ R, F l c := Finset.sum_comm
    _ = ∑ c ∈ T, ∑ l ∈ S, F l c := by
      apply Finset.sum_congr rfl
      intro c hc
      apply sum_eq_sum_of_nonzero_support
      · intro l hl hf
        exact hS c hc l hf
      · intro l hl hf
        exact hR l c hf
    _ = ∑ l ∈ S, ∑ c ∈ T, F l c := Finset.sum_comm
    _ = _ := complete_level_geometric_mellin_exchange g hY0 hL T hn hm a b

end
end Erdos287.SpectralProbe
