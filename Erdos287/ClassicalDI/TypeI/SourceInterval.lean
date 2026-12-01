import Erdos287.ClassicalDI.TypeI.Geometry.SourceCell
import Erdos287.ClassicalDI.TypeI.IntervalCell

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open Dispersion.GammaFactored

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem typeIMainUpper_cube_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock : ℕ) :
    (typeIMainUpper N mainBlock : ℝ) ≤ N ^ (3 : ℕ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hn : typeIMainUpper N mainBlock ≤ ⌊N ^ (bs + 4 * δ ^ 2)⌋₊ := min_le_left _ _
  have hr : (typeIMainUpper N mainBlock : ℝ) ≤ (⌊N ^ (bs + 4 * δ ^ 2)⌋₊ : ℝ) := by exact_mod_cast hn
  apply hr.trans
  apply (Nat.floor_le (Real.rpow_nonneg hN0.le _)).trans
  exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [bs, δ] : bs + 4 * δ ^ 2 ≤ (3 : ℕ))).trans_eq
    (Real.rpow_natCast N 3)

theorem sourceIntervalBlock_paid_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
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
    (hβ : ∀ v ∈ V, ‖β v‖ ≤ N ^ (2 * DITail.omega))
    (hRN : ∀ r ∈ R, ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hCN : ∀ c ∈ C, ((d * c : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) *
      ‖actualFirstIntervalBlock A e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f.long f.short auxBlock d β M twist
        (firstPairCutoff A e N
          (boxSelectedLower box (hbBoxOuterSelection
            (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box)) auxBlock mainBlock)
        (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock) R C V‖ ≤
      x * (1 + |twist|) ^ (16 : ℕ) * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11) := by
  classical
  let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  let Y := firstPairCutoff A e N
    (boxSelectedLower box (hbBoxOuterSelection
      (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box)) auxBlock mainBlock
  let Z := actualFirstIntervalBlock A e N hN1 f.long f.short auxBlock d β M twist Y
    (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock) R C V
  by_cases hz : Z = 0
  · change _ * ‖Z‖ ≤ _
    rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (Threshold.pos_of_quarter_le (hN.trans hNx)).le (pow_nonneg (by linarith only [abs_nonneg twist]) 16))
      (Real.rpow_nonneg (Threshold.pos_of_quarter_le (hN.trans hNx)).le _)
  · obtain ⟨G⟩ := sourceActiveCell_nonempty A e hD hN hNx hxN hM0 auxBlock mainBlock hblock w f
      d R₀ C₀ bv hd hR₀ hC₀ hdcap Prime block j hj hj4 box hactive hI hxblock hMlo hMhi hm
      β twist R C V hR hC hV hfR hfC hβV hz
    obtain ⟨a, r, hr, c, hc, hq⟩ := actualFirstIntervalBlock_interval_witness A e N hN1 f.long f.short
      auxBlock d β M twist Y _ _ R C V hz
    have hLU : typeIMainLower N mainBlock ≤ typeIMainUpper N mainBlock := hq.1.le.trans hq.2
    have hp := G.interval_paid f.long f.short f.long_norm f.short_norm β twist
      (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock)
      R C V hR hC hV hCN hβ hRN (fun _ => hLU) (fun _ => typeIMainUpper_cube_M0 hN mainBlock)
    have hMpow : x ^ scaleExponent x M = M := rpow_scaleExponent
      ((one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx) hM0
    simpa only [hMpow] using hp

end
end Erdos287.ClassicalDI.TypeI
