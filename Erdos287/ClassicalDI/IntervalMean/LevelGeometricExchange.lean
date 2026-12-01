import Erdos287.SpectralProbe.LevelModuli
import Erdos287.SpectralProbe.LogTestProfile
import Erdos287.ClassicalDI.IntervalMean.LevelMellinSum

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial BesselTransform
open SpectralProbe Tests
open scoped Topology

set_option backward.isDefEq.respectTransparency false

theorem mem_physicalLevelMultipliers_iff (c l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    {d : ℝ} (hd : 0 < d) :
    l ∈ physicalLevelMultipliers c hn.ne' hm.ne' hd ↔
      d ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)) := by
  rw [physicalLevelMultipliers, Finset.mem_map_equiv, Equiv.symm_symm,
    mem_ordinaryPhysicalModuli_iff hn.ne' hm.ne' hd, levelModulusEquiv_physicalArgument c l hn hm]

theorem full_multiplier_sum_eq_ordinary (c : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    {d : ℝ} (hd : 0 < d) (φ : ℝ → ℂ) (hφ : ∀ x, 0 < x → x < d → φ x = 0)
    (S : Finset ℕ+) (hS : physicalLevelMultipliers c hn.ne' hm.ne' hd ⊆ S) :
    (∑ l ∈ S, levelKloostermanCoefficient l c n m *
      φ (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))) =
      ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne' hd φ := by
  classical
  rw [← ordinaryPhysicalGeometricSum_eq_multipliers c hn hm hd φ]
  symm
  apply Finset.sum_subset hS
  intro l hl hnot
  have hx : 0 < 4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hlR : (0 : ℝ) < l := by exact_mod_cast l.pos
    have hcR : (0 : ℝ) < c := by exact_mod_cast c.pos
    positivity
  have hlt := lt_of_not_ge (fun hh ↦ hnot ((mem_physicalLevelMultipliers_iff c l hn hm hd).mpr hh))
  rw [hφ _ hx hlt, mul_zero]

def exchangeLevelMultipliers (T : Finset ℕ+) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {d : ℝ} (hd : 0 < d) : Finset ℕ+ := by
  classical
  exact T.biUnion (fun c ↦ physicalLevelMultipliers c hn hm hd)

theorem complete_level_geometric_mellin_exchange {Y L : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hL : 0 < L) (T : Finset ℕ+) {n m : ℤ}
    (hn : 0 < n) (hm : 0 < m) (a b : ℤ → ℂ) :
    (∑ l ∈ exchangeLevelMultipliers T hn.ne' hm.ne' (div_pos (Real.exp_pos (-10)) hY),
      ∑ c ∈ T, levelKloostermanCoefficient l c n m *
        (star (a m) * b n * (Tests.levelWeight (Real.log ((l : ℝ) / L)) *
          g.physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))))) =
      ∫ s : ℝ, Tests.levelFourierDensity s *
        ∑ c ∈ T, levelMellinPhase Y L c s * star (spectralTwist a (-s / 2) m) *
          spectralTwist b (s / 2) n *
            ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne'
              (div_pos (Real.exp_pos (-10)) hY) (g.mellinTwist s).physical := by
  classical
  let hd := div_pos (Real.exp_pos (-10)) hY
  let S := exchangeLevelMultipliers T hn.ne' hm.ne' hd
  rw [finite_level_mellin_exchange g hY hL S T hn hm a b]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hS : physicalLevelMultipliers c hn.ne' hm.ne' hd ⊆ S := by
    intro l hl
    exact Finset.mem_biUnion.mpr ⟨c, hc, hl⟩
  have hφ : ∀ x, 0 < x → x < Real.exp (-10) / Y → (g.mellinTwist s).physical x = 0 := by
    intro x hx hxd
    by_contra hne
    exact (not_le_of_gt hxd) (logTest_physical_support (g.mellinTwist s) hY hne).1
  have he := full_multiplier_sum_eq_ordinary c hn hm hd (g.mellinTwist s).physical hφ S hS
  have hfactor : (∑ l ∈ S, levelKloostermanCoefficient l c n m *
        star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
        (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))) =
      (star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n) *
        ∑ l ∈ S, levelKloostermanCoefficient l c n m *
          (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [hfactor, he]
  ring

end
end Erdos287.ClassicalDI.IntervalMean
