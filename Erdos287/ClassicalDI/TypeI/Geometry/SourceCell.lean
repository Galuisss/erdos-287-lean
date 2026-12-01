import Erdos287.ClassicalDI.TypeI.Geometry.ActiveCell
import Erdos287.ClassicalDI.TypeI.Activity

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open Dispersion.GammaFactored

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem sourceActiveCell_nonempty {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x M : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * DITail.omega)) (hM0 : 0 < M)
    (auxBlock mainBlock : ℕ) (hblock : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock))
    (w : ArithmeticFunction ℂ)
    (f : SplitData x (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) -
      3 * dyadicLabelExponent x auxBlock - τ) w)
    (d R₀ C₀ bv : ℕ) (hd : 0 < d) (hR₀ : 0 < R₀) (hC₀ : 0 < C₀)
    (hdcap : (d : ℝ) ≤ x ^ typeISmoothingExponent)
    (Prime : Finset ℕ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes Prime block j)
    (hI : hbBoxTypeI (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box)
    (hxblock : x = Erdos287.FactorableUpper.dyadicUpper block)
    (hMlo : (boxSelectedLower box (hbBoxOuterSelection
      (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box) : ℝ) / 2 ≤ M)
    (hMhi : M ≤ boxSelectedLower box (hbBoxOuterSelection
      (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box))
    (hm : scaleExponent x M ≤ dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 1 / 100)
    (β : ℕ → ℂ) (twist : ℝ) (R C V : Finset ℕ)
    (hR : R ⊆ Ico R₀ (2 * R₀)) (hC : C ⊆ Ico C₀ (2 * C₀))
    (hV : V ⊆ Ico (2 ^ bv) (2 ^ (bv + 1)))
    (hfR : ∀ r ∈ R, f.long (d * r) ≠ 0) (hfC : ∀ c ∈ C, f.short (d * c) ≠ 0)
    (hβV : ∀ v ∈ V, hbBoxRight (dyadicHBCutoff block) j box
      (hbBoxOuterSelection (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box) v ≠ 0)
    (hsource : actualFirstIntervalBlock A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f.long f.short auxBlock d β M twist
      (firstPairCutoff A e N
        (boxSelectedLower box (hbBoxOuterSelection
          (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box)) auxBlock mainBlock)
      (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock) R C V ≠ 0) :
    Nonempty (ActiveCellGeometry A e N x auxBlock mainBlock
      (scaleExponent x ((d * R₀ : ℕ) : ℝ)) (scaleExponent x M) d R₀ C₀ bv Prime
      (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box
      (firstPairCutoff A e N
        (boxSelectedLower box (hbBoxOuterSelection
          (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box)) auxBlock mainBlock)) := by
  classical
  let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  let θ := dyadicLabelExponent x auxBlock
  let ξ := dyadicLabelExponent x mainBlock
  let ρ := scaleExponent x ((d * R₀ : ℕ) : ℝ)
  let m := scaleExponent x M
  let σ₀ := σ θ ξ
  let Mlong : ℝ := boxSelectedLower box (hbBoxOuterSelection σ₀ block j box)
  let Y := firstPairCutoff A e N Mlong auxBlock mainBlock
  have hx := hN.trans hNx
  have hx1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
  have hRphys0 : (0 : ℝ) < ((d * R₀ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hR₀
  have hRpow : x ^ ρ = (d : ℝ) * R₀ := by
    dsimp only [ρ]
    rw [rpow_scaleExponent hx1 hRphys0, Nat.cast_mul]
  have hMpow : x ^ m = M := rpow_scaleExponent hx1 hM0
  obtain ⟨r, hr, c, hc, hq⟩ := actualFirstIntervalBlock_main_witness A e N hN1 hx1 f.long f.short
    auxBlock mainBlock d β M twist Y R C V hsource
  obtain ⟨v, hv⟩ := actualFirstIntervalBlock_right_nonempty A e N hN1 f.long f.short
    auxBlock d β M twist Y _ _ R C V hsource
  have hrb := mem_Ico.mp (hR hr)
  have hcb := mem_Ico.mp (hC hc)
  have hvb := mem_Ico.mp (hV hv)
  have hrlo : x ^ ρ ≤ ((d * r : ℕ) : ℝ) := by
    rw [hRpow]
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrb.1) (Nat.cast_nonneg _)
  have hrhi : ((d * r : ℕ) : ℝ) ≤ 2 * x ^ ρ := by
    rw [hRpow]
    have hh := mul_le_mul_of_nonneg_left (by exact_mod_cast hrb.2.le : (r : ℝ) ≤ 2 * R₀) (Nat.cast_nonneg d)
    convert hh using 1 <;> push_cast <;> ring
  have hq' : x ^ ξ ≤ ((d * r : ℕ) : ℝ) * (d * c : ℕ) := by
    simpa only [Nat.cast_mul] using hq.1
  have hreg := typeI_region_of_scaled_source_support hx hblock hM0 w f
    (hfR r hr) (hfC c hc) hrlo hrhi hq' box hI hxblock hMlo
  have hY0 : 0 ≤ Y := (by norm_num : (0 : ℝ) ≤ 2).trans (typeIPowerHeight_ge_two
    (M := Mlong) (Q := (firstPairModulusCap A e auxBlock mainBlock : ℝ)) hN1.le)
  have hYcap : Y ≤ firstPairCutoff A e N (x ^ m) auxBlock mainBlock := by
    rw [hMpow]
    exact firstPairCutoff_antitone A e (Threshold.pos_of_quarter_le hN).le hM0 hMhi auxBlock mainBlock
  exact ⟨{
    threshold := hN
    larger_scale := hNx
    relative_scale := hxN
    template_bound := hD
    region := hreg
    moderate := hm
    divisor_pos := hd
    long_pos := hR₀
    short_pos := hC₀
    divisor_length := hdcap
    long_power := hRpow.symm
    height_nonneg := hY0
    height_cap := hYcap
    left_witness := r
    short_witness := c
    long_witness_bounds := ⟨hrb.1, hrb.2.le⟩
    short_witness_bounds := ⟨hcb.1, hcb.2.le⟩
    main_witness_bounds := hq
    right_witness := v
    hb_order_pos := hj
    hb_order_upper := hj4
    hb_active := hactive
    right_witness_nonzero := hβV v hv
    right_witness_bounds := hvb
    prime_scale := hxblock
    mellin_lower := by rw [hMpow]; exact hMlo
    mellin_upper := by rw [hMpow]; exact hMhi }⟩

end
end Erdos287.ClassicalDI.TypeI
