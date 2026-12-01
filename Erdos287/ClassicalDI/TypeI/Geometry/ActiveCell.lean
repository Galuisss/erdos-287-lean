import Erdos287.ClassicalDI.TypeI.Geometry.BoxData
import Erdos287.ClassicalDI.TypeI.Geometry.CapProduction
import Erdos287.ClassicalDI.Dispersion.GammaFactored.ScaledPhysical

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

structure ActiveCellGeometry {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N x : ℝ)
    (auxBlock mainBlock : ℕ) (ρ m : ℝ) (d R₀ C₀ bv : ℕ)
    (Prime : Finset ℕ) (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (Y : ℝ) where
  threshold : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N
  larger_scale : N ≤ x
  relative_scale : x ≤ N ^ (1 + 2 * DITail.omega)
  template_bound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)
  region : Payment.TypeIRegion (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) ρ m
  moderate : m ≤ dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 1 / 100
  divisor_pos : 0 < d
  long_pos : 0 < R₀
  short_pos : 0 < C₀
  divisor_length : (d : ℝ) ≤ x ^ typeISmoothingExponent
  long_power : (d : ℝ) * R₀ = x ^ ρ
  height_nonneg : 0 ≤ Y
  height_cap : Y ≤ firstPairCutoff A e N (x ^ m) auxBlock mainBlock
  left_witness : ℕ
  short_witness : ℕ
  long_witness_bounds : R₀ ≤ left_witness ∧ left_witness ≤ 2 * R₀
  short_witness_bounds : C₀ ≤ short_witness ∧ short_witness ≤ 2 * C₀
  main_witness_bounds :
    x ^ dyadicLabelExponent x mainBlock ≤ ((d * left_witness) * (d * short_witness) : ℕ) ∧
      (((d * left_witness) * (d * short_witness) : ℕ) : ℝ) ≤ 2 * x ^ dyadicLabelExponent x mainBlock
  right_witness : ℕ
  hb_order_pos : 1 ≤ j
  hb_order_upper : j ≤ 4
  hb_active : box ∈ activeFactorBoxes Prime block j
  right_witness_nonzero :
    hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) right_witness ≠ 0
  right_witness_bounds : 2 ^ bv ≤ right_witness ∧ right_witness < 2 ^ (bv + 1)
  prime_scale : x = Erdos287.FactorableUpper.dyadicUpper block
  mellin_lower : (boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) : ℝ) / 2 ≤ x ^ m
  mellin_upper : x ^ m ≤ boxSelectedLower box (hbBoxOuterSelection σ₀ block j box)

namespace ActiveCellGeometry

variable {n : ℕ} {A : IntegerTemplate sieveDimension} {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension}
  {N x ρ m Y : ℝ} {auxBlock mainBlock d R₀ C₀ bv block j : ℕ} {Prime : Finset ℕ} {σ₀ : ℝ}
  {box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ}
  (G : ActiveCellGeometry A e N x auxBlock mainBlock ρ m d R₀ C₀ bv Prime σ₀ block j box Y)

def cappedHeight (b : ℕ) : ℕ := min (2 ^ b) ⌊Y⌋₊

include G in
theorem cappedHeight_le (b : ℕ) : (cappedHeight (Y := Y) b : ℝ) ≤ Y := by
  have hn : cappedHeight (Y := Y) b ≤ ⌊Y⌋₊ := min_le_right _ _
  have hr : (cappedHeight (Y := Y) b : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hn
  exact hr.trans (Nat.floor_le G.height_nonneg)

theorem cappedHeight_eq {b : ℕ} (hb : b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊)) : cappedHeight (Y := Y) b = 2 ^ b := by
  apply min_eq_left
  obtain ⟨t, ht, he⟩ := mem_image.mp hb
  have ht0 : 0 < t := (mem_Icc.mp ht).1
  have hp : 2 ^ b ≤ t := by rw [← he]; exact Nat.pow_log_le_self 2 ht0.ne'
  exact hp.trans (mem_Icc.mp ht).2

def scales (negative : Bool) (b : ℕ) :
    FixedScales x (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) ρ m := by
  let ε := unitRegularSign negative
  have hε : ε.natAbs = 1 := by cases negative <;> norm_num [ε, unitRegularSign]
  let T := 4 * ((Gram.actualGramFrequency A e ε).natAbs : ℝ) * R₀ * cappedHeight (Y := Y) b
  have hcap : T ≤ x ^ (ρ + max 0 (dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock - m) + scaleSlack / 2) :=
    actualDeterminantCap_power_M0 A e G.template_bound G.threshold G.larger_scale auxBlock mainBlock
      d R₀ (cappedHeight (Y := Y) b) G.divisor_pos G.long_power le_rfl
      ((G.cappedHeight_le b).trans G.height_cap) hε
  have hU := firstAuxUnitScale_bounds_M0 A e G.template_bound G.threshold G.larger_scale auxBlock
  apply Dispersion.GammaFactored.fixedScalesOfScaledSupport (G.threshold.trans G.larger_scale)
    (firstAuxUnitScale A e auxBlock) T (firstAuxUnitScale_gt_one A e auxBlock) hU.1 hU.2 hcap
    d R₀ C₀ G.left_witness G.short_witness ((d * G.left_witness) * (d * G.short_witness))
    G.divisor_pos G.divisor_length G.long_witness_bounds G.short_witness_bounds
    (by simpa only [Nat.cast_mul] using G.long_power) rfl G.main_witness_bounds
    Prime σ₀ block j G.right_witness bv G.hb_order_pos G.hb_order_upper box G.hb_active
    G.right_witness_nonzero G.right_witness_bounds G.prime_scale G.mellin_lower G.mellin_upper

theorem scales_unit (negative : Bool) (b : ℕ) : (G.scales negative b).U = firstAuxUnitScale A e auxBlock := rfl
theorem scales_short (negative : Bool) (b : ℕ) : (G.scales negative b).C = C₀ := rfl
theorem scales_free (negative : Bool) (b : ℕ) : (G.scales negative b).D = (2 : ℝ) ^ bv := rfl
theorem scales_long (negative : Bool) (b : ℕ) : (G.scales negative b).R = (d : ℝ) * R₀ := by
  change ((d * R₀ : ℕ) : ℝ) = _
  exact Nat.cast_mul d R₀

theorem scales_cap (negative : Bool) {b : ℕ} (hb : b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊)) :
    (G.scales negative b).Wcap =
      4 * ((Gram.actualGramFrequency A e (unitRegularSign negative)).natAbs : ℝ) * R₀ * (((2 : ℕ) ^ b : ℕ) : ℝ) := by
  change 4 * ((Gram.actualGramFrequency A e (unitRegularSign negative)).natAbs : ℝ) * R₀ *
    cappedHeight (Y := Y) b = _
  rw [cappedHeight_eq hb]

attribute [local irreducible] scales

include G in
theorem height_le_common {b : ℕ} (hb : b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊)) :
    (((2 : ℕ) ^ b : ℕ) : ℝ) ≤ firstPairCutoff A e N (x ^ m) auxBlock mainBlock := by
  have hh : (((2 : ℕ) ^ b : ℕ) : ℝ) ≤ Y := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using firstDyadicHeight_le_cutoff G.height_nonneg hb
  exact hh.trans G.height_cap

theorem native (negative : Bool) {b : ℕ} (hb : b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊))
    (R C V : Finset ℕ) (hR : R ⊆ Ico R₀ (2 * R₀))
    (hC : C ⊆ Ico C₀ (2 * C₀)) (hV : V ⊆ Ico (2 ^ bv) (2 ^ (bv + 1))) :
    Gram.NativeBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le G.threshold))
      auxBlock (G.scales negative b) d R₀ (2 ^ b) (unitRegularSign negative)
      R (dyadicSlice (Icc 1 ⌊Y⌋₊) b) C V := by
  apply actualNativeBox_of_scales A e G.template_bound G.threshold G.larger_scale auxBlock mainBlock
    G.region G.moderate (G.scales negative b) d R₀ (2 ^ b) G.divisor_pos G.long_pos (by positivity)
    G.divisor_length G.long_power le_rfl
    (G.height_le_common hb)
    (unitRegularSign negative) (by cases negative <;> norm_num [unitRegularSign]) R _ C V hR
  · intro t ht
    have htp := (mem_Icc.mp (mem_filter.mp ht).1).1
    have hh := dyadicSlice_positive_bounds _ ht htp
    simpa only [pow_succ, mul_comm] using mem_Ico.mpr hh
  · intro c hc
    rw [G.scales_short]
    exact ⟨by exact_mod_cast (mem_Ico.mp (hC hc)).1, by exact_mod_cast (mem_Ico.mp (hC hc)).2.le⟩
  · intro v hv
    rw [G.scales_free]
    have hh := mem_Ico.mp (hV hv)
    refine ⟨by exact_mod_cast hh.1, ?_⟩
    exact_mod_cast (by simpa only [pow_succ, mul_comm] using hh.2.le : v ≤ 2 * 2 ^ bv)
  · exact G.scales_unit negative b
  · exact G.scales_long negative b
  · exact G.scales_cap negative hb

theorem lengths (negative : Bool) {b : ℕ} (hb : b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊)) :
    Gram.BoxLengths (G.scales negative b) d R₀ (2 ^ b) (firstAuxModulusCap A e auxBlock)
      (x ^ (2 * scaleSlack)) := by
  apply actualBoxLengths_of_scales A e G.template_bound G.threshold G.larger_scale auxBlock mainBlock
    G.region (G.scales negative b) d R₀ (2 ^ b) G.divisor_pos G.long_pos (by positivity)
    G.divisor_length G.long_power
    (G.height_le_common hb)
    (unitRegularSign negative) (by cases negative <;> norm_num [unitRegularSign])
    (G.scales_long negative b) (G.scales_cap negative hb)

end ActiveCellGeometry
end
end Erdos287.ClassicalDI.TypeI
