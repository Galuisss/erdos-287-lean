import Erdos287.SpectralProbe.LevelWeightSupport
import Erdos287.SpectralProbe.ExceptionalRealMean

namespace Erdos287.SpectralProbe

noncomputable section

open BesselOrder

theorem source_geometric_modulus_lower_strict {L l c P Y n m : ℝ}
    (hL : 0 < L) (hl : 0 < l) (hc : 0 < c) (hP : 0 < P) (hY : 0 < Y)
    (hn : P ≤ n) (hm : P ≤ m)
    (hw : levelLogWeight (Real.log (l / L)) ≠ 0)
    (hφ : phi Y (4 * Real.pi * Real.sqrt (n * m) / (l * c)) ≠ 0) :
    P * Y / L < c := by
  have hn0 := hP.trans_le hn
  have hm0 := hP.trans_le hm
  have hs : P ≤ Real.sqrt (n * m) := by
    have he := Real.sq_sqrt (mul_pos hn0 hm0).le
    have hh := mul_le_mul hn hm hP.le hn0.le
    nlinarith [Real.sqrt_nonneg (n * m)]
  have hlu := (levelLogWeight_level_support hL hl hw).2
  have hupp := (div_le_iff₀ (mul_pos hl hc)).mp (phi_support hY hφ).2
  have hupp' : (4 * Real.pi * Real.sqrt (n * m)) * (1000 * Y) ≤ 3 * (l * c) := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1000 * Y)).mp
      (by simpa only [div_mul_eq_mul_div] using hupp)
    linarith
  have hA : 4 * P ≤ 4 * Real.pi * Real.sqrt (n * m) := by
    have hh := mul_le_mul (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) hs hP.le Real.pi_pos.le
    nlinarith only [hh]
  have hlow := mul_le_mul_of_nonneg_right hA (show 0 ≤ 1000 * Y by positivity)
  by_contra hnot
  have hcc := (le_div_iff₀ hL).mp (not_lt.mp hnot)
  have hprod := mul_le_mul_of_nonneg_right hlu hc.le
  have hpos := mul_pos hP hY
  nlinarith only [hupp', hlow, hcc, hprod, hpos]

theorem level_exchange_eighteen_windows {C : ℝ} (hC : 0 < C) (c : ℕ+)
    (hc : C < (c : ℝ)) (hc' : (c : ℝ) ≤ 100000 * C) :
    ∃ i : Fin 18, (c : ℕ) ∈ spectralLevelWindow ((2 : ℝ) ^ i.val * C) := by
  have hex : ∃ i : ℕ, (c : ℝ) ≤ (2 : ℝ) ^ (i + 1) * C := by
    refine ⟨16, ?_⟩
    norm_num
    linarith only [hc', hC]
  let i := Nat.find hex
  have hib : i ≤ 16 := Nat.find_min' hex (by norm_num; linarith only [hc', hC])
  have hupper : (c : ℝ) ≤ (2 : ℝ) ^ (i + 1) * C := Nat.find_spec hex
  have hlower : (2 : ℝ) ^ i * C < (c : ℝ) := by
    by_cases hi : i = 0
    · simpa only [hi, pow_zero, one_mul] using hc
    · have hpred : i - 1 < Nat.find hex := by change i - 1 < i; omega
      have hmin := Nat.find_min hex hpred
      rw [show i - 1 + 1 = i by omega] at hmin
      exact lt_of_not_ge hmin
  refine ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.pos, ?_⟩, hlower⟩⟩
  apply Nat.le_floor
  convert hupper using 1 <;> ring

end
end Erdos287.SpectralProbe
