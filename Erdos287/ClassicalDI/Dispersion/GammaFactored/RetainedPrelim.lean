import Erdos287.ClassicalDI.Dispersion.GammaFactored.TypeIIActual
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.PhysicalData
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.DeletionGeometry
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.NativeCarrier
import Erdos287.ClassicalDI.SharedShort.HB.Columns

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  SieveModel.markedCoefficients retainedLabelCarrier retainedAuxiliaryRoots actualDensityLabels

def retainedAux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) : Finset ℕ :=
  (SharedShort.Native.actualSharedPairCarrier A e N hN auxBlock mainBlock).image Prod.snd

def retainedWF (N : ℝ) : Finset ℕ := Icc 1 ⌊N ^ (3 / 5 : ℝ)⌋₊ ∩ typeIWFCarrier N

theorem retainedAux_support {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) :
    retainedAux A e N hN auxBlock mainBlock ⊆ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  rw [SharedShort.Native.actualSharedPairCarrier_eq_gamma] at hp
  exact (mem_product.mp hp).2

theorem retainedWF_support (N : ℝ) : retainedWF N ⊆ typeIWFCarrier N := inter_subset_right

theorem retained_first_exponent_bounds {θ ξ ν ρ : ℝ} (h : Payment.TypeIIRegion θ ξ ν ρ) :
    0 ≤ θ ∧ θ ≤ 1 / 1000 ∧ 0 ≤ ρ ∧ ρ ≤ 47 / 100 ∧ 0 ≤ ξ - ρ ∧ ξ - ρ ≤ 1 / 3 := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hν0, hν1, hρ0, hρ1⟩
  dsimp [σ, δ, τ, b, Payment.dyadicSlack] at *
  repeat' constructor
  all_goals linarith

theorem retained_double_power {N x u t : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v)) (hu : 0 ≤ u)
    (ht : IntervalMean.v + (1 + 2 * IntervalMean.v) * u ≤ t) : 2 * x ^ u ≤ N ^ t := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have h2 : (2 : ℝ) ≤ N ^ IntervalMean.v :=
    (by norm_num : (2 : ℝ) ≤ 100).trans (hundred_le_omega_power hN)
  calc
    _ ≤ N ^ IntervalMean.v * (N ^ (1 + 2 * IntervalMean.v)) ^ u :=
      mul_le_mul h2 (Real.rpow_le_rpow (hN0.trans_le hNx).le hxN hu)
        (Real.rpow_nonneg (hN0.trans_le hNx).le _) (Real.rpow_nonneg hN0.le _)
    _ = N ^ (IntervalMean.v + (1 + 2 * IntervalMean.v) * u) := by
      rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 ht

theorem retained_first_caps {N x ν V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v)) (auxBlock mainBlock c : ℕ)
    (wf : WFBoxGeometry N x ν auxBlock mainBlock c V) :
    2 * (2 : ℝ) ^ auxBlock ≤ N ^ (1 / 10 : ℝ) ∧
      2 * ((2 : ℝ) ^ mainBlock / (2 : ℝ) ^ c) ≤ N ^ (1 / 2 : ℝ) ∧
      2 * (2 : ℝ) ^ c ≤ N ^ (1 / 2 : ℝ) := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  obtain ⟨hθ0, hθ1, hρ0, hρ1, hs0, hs1⟩ := retained_first_exponent_bounds wf.region
  have hQ := rpow_dyadicLabelExponent hx1 auxBlock
  have hp := wfRho_powers hx1 mainBlock c
  refine ⟨?_, ?_, ?_⟩
  · rw [← hQ]
    apply retained_double_power hN hNx hxN hθ0
    norm_num [IntervalMean.v]
    norm_num [IntervalMean.v] at hθ1
    linarith only [hθ1]
  · have hh := retained_double_power hN hNx hxN hρ0 (t := 1 / 2) (by
      norm_num [IntervalMean.v] at hρ1 ⊢; linarith only [hρ1])
    simpa only [hp.1, wfMainScale, wfShortScale] using hh
  · have hh := retained_double_power hN hNx hxN hs0 (t := 1 / 2) (by
      norm_num [IntervalMean.v] at hs1 ⊢; linarith only [hs1])
    simpa only [hp.2, wfShortScale] using hh

theorem retained_window_bounds (X Y block : ℕ) (hX : 0 < X)
    (hb : block ∈ dyadicSlices (Ioc X Y)) :
    0 < Y ∧ 0 < hbWindowLower X block ∧ 0 < hbWindowUpper Y block ∧
      hbWindowLower X block ≤ hbWindowUpper Y block ∧
      hbWindowUpper Y block ≤ 4 * hbWindowLower X block ∧ hbWindowUpper Y block ≤ 2 * Y := by
  obtain ⟨m, hm, hi⟩ := mem_image.mp hb
  have hslice : m ∈ dyadicSlice (Ioc X Y) block := mem_filter.mpr ⟨hm, hi⟩
  have hnon := hbWindow_nonempty_bounds hslice
  have hlo : X ≤ hbWindowLower X block := le_max_left _ _
  have hp : 2 ^ block - 1 ≤ hbWindowLower X block := le_max_right _ _
  have hup : hbWindowUpper Y block ≤ 2 ^ (block + 1) - 1 := min_le_right _ _
  have huY : hbWindowUpper Y block ≤ Y := min_le_left _ _
  have hpow := Nat.two_pow_pos block
  rw [pow_succ] at hup
  have hXY := mem_Ioc.mp hm
  exact ⟨by omega, hX.trans_le hlo, (hX.trans_le hlo).trans_le hnon, hnon, by omega, by omega⟩

theorem retained_beta_norm {N x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) {Y HU j a b : ℕ}
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (len : SharedShort.HB.CellLengths N x Y HU j a b box selection) (m : ℕ) :
    ‖hbRawShortColumn HU j b box selection m‖ ≤ x ^ IntervalMean.v := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hlog := Real.log_le_log hN0 hNx
  have hVupper := len.short_upper.trans (Real.exp_le_exp.mpr (by linarith only [hlog] : Real.log N / 3 ≤ Real.log x / 3))
  have hband : (2 : ℝ) ^ (b + 1) ≤ x ^ (3 : ℕ) := by
    rw [pow_succ]
    have hh := len.short_N.trans (pow_le_pow_left₀ hN0.le hNx 3)
    convert hh using 1 <;> ring
  exact SharedShort.HB.short_column_uniform_M0 HU j b hj hj4 box selection len.factors len.maximal
    (hN.trans hNx) hVupper len.factor_lower hband m

theorem retained_beta_support (HU j b : ℕ) (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length)) (m : ℕ)
    (hm : m ∉ Ico (2 ^ b) (2 * 2 ^ b)) : hbRawShortColumn HU j b box selection m = 0 := by
  have hn : m ∉ Ico (2 ^ b) (2 ^ (b + 1)) := by simpa only [pow_succ, mul_comm] using hm
  change ((if m ∈ Ico (2 ^ b) (2 ^ (b + 1)) then hbBoxRight HU j box selection m else 0 : ℝ) : ℂ) = 0
  rw [ite_eq_right hn, Complex.ofReal_zero]

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
