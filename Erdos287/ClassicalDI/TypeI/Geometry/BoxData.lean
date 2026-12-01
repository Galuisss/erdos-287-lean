import Erdos287.ClassicalDI.TypeI.Geometry.NativeData
import Erdos287.ClassicalDI.TypeI.Gram.BoxModels

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem actualBoxLengths_of_scales {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x m ρ : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (auxBlock mainBlock : ℕ)
    (h : Payment.TypeIRegion (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) ρ m)
    (g : FixedScales x (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) ρ m)
    (d R₀ H₀ : ℕ) (hd : 0 < d) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀)
    (hdcap : (d : ℝ) ≤ x ^ typeISmoothingExponent)
    (hRpow : (d : ℝ) * R₀ = x ^ ρ)
    (hHcap : (H₀ : ℝ) ≤ firstPairCutoff A e N (x ^ m) auxBlock mainBlock)
    (ε : ℤ) (hε : ε.natAbs = 1)
    (hgR : g.R = (d : ℝ) * R₀)
    (hgW : g.Wcap = 4 * ((Gram.actualGramFrequency A e ε).natAbs : ℝ) * R₀ * H₀) :
    Gram.BoxLengths g d R₀ H₀ (firstAuxModulusCap A e auxBlock) (x ^ (2 * scaleSlack)) := by
  have hx := hN.trans hNx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hx0 := Threshold.pos_of_quarter_le hx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR0 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hH0 : (0 : ℝ) < H₀ := by exact_mod_cast hH₀
  have hF0 := (zero_le_one.trans (firstAuxModulusCap_one_le A e auxBlock))
  have hF := firstAuxModulusCap_power_M0 A e hD hN hNx auxBlock
  have hH := firstCompletion_length (lt_of_lt_of_le
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hNx) h hF0 hF
    hd0 hdcap hRpow hH0.le
    (hHcap.trans (firstPairCutoff_power_M0 A e hD hN hNx le_rfl auxBlock mainBlock))
  have hHlong : (H₀ : ℝ) ≤ R₀ :=
    (le_mul_of_one_le_left hH0.le (firstAuxModulusCap_one_le A e auxBlock)).trans hH
  have hRlong : (R₀ : ℝ) ≤ x ^ ρ := by
    rw [← hRpow]
    exact le_mul_of_one_le_left hR0.le hd1
  have hLg : 1 ≤ x ^ (2 * scaleSlack) := Real.one_le_rpow hx1 (by norm_num [scaleSlack, Payment.dyadicSlack])
  have h4 : (4 : ℝ) ≤ x ^ (2 * scaleSlack) :=
    (four_le_halfSlack_power hx).trans (Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num [scaleSlack, Payment.dyadicSlack]))
  have h8 : (8 : ℝ) ≤ x ^ DITail.omega :=
    (by norm_num : (8 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power hx)
  have hA := actualGramFrequency_le_omega A e hD hN hNx hε
  refine {
    stretch_one := hLg
    fixed_nonneg := hF0
    fixed_cap := ?_
    short_cap := ?_
    free_cap := ?_
    height_cap := ?_
    natural_cap := ?_
    unit_cap := ?_
    modulus_cap := ?_
    determinant_cap := ?_ }
  · apply hF.trans
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [scaleSlack, Payment.dyadicSlack, DITail.omega] <;> linarith)
  · apply g.short_hi.trans
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [scaleSlack, Payment.dyadicSlack] <;> linarith)
  · apply g.free_hi.trans
    rw [show x ^ (2 * scaleSlack) * x = x ^ (2 * scaleSlack + 1) by
      rw [Real.rpow_add hx0, Real.rpow_one], ← Real.rpow_sub hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [scaleSlack, Payment.dyadicSlack] <;> linarith)
  · apply (hHlong.trans hRlong).trans
    exact le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) (Real.one_le_rpow hx1 h.theta_lo)
  · have hprod : firstAuxModulusCap A e auxBlock * d ^ 2 * R₀ * g.C ≤
        x ^ (dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock +
          2 * DITail.omega + typeISmoothingExponent + scaleSlack) := by
      calc
        _ = firstAuxModulusCap A e auxBlock * (d : ℝ) * (x ^ ρ) * g.C := by rw [← hRpow]; ring
        _ ≤ x ^ (dyadicLabelExponent x auxBlock + 2 * DITail.omega) *
            x ^ typeISmoothingExponent * x ^ ρ *
              x ^ (dyadicLabelExponent x mainBlock - ρ + scaleSlack) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul hF hdcap hd0.le (by positivity)) (by positivity))
            g.short_hi (by linarith [Real.rpow_nonneg hx0.le (dyadicLabelExponent x mainBlock - ρ - scaleSlack), g.short_lo])
            (by positivity)
        _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
    apply (div_le_div_of_nonneg_right hprod (Real.rpow_nonneg hx0.le _)).trans
    rw [← Real.rpow_mul_natCast hx0.le]
    simp only [← Real.rpow_add hx0, ← Real.rpow_sub hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    norm_num [scaleSlack, Payment.dyadicSlack, DITail.omega, typeISmoothingExponent] <;> linarith
  · apply g.unit_hi.trans
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [scaleSlack, Payment.dyadicSlack] <;> linarith)
  · rw [hgR, hRpow]
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  · rw [hgW]
    have hRle : (R₀ : ℝ) ≤ x ^ ρ := hRlong
    calc
      _ ≤ 8 * x ^ DITail.omega * x ^ ρ * H₀ := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul hA hRle hR0.le (Real.rpow_nonneg hx0.le DITail.omega)) hH0.le
        convert mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 8) using 1 <;> ring
      _ ≤ (x ^ DITail.omega * x ^ DITail.omega) * (x ^ ρ * H₀) := by
        convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hx0.le _))
          (show 0 ≤ x ^ ρ * H₀ by positivity) using 1 <;> ring
      _ ≤ _ := by
        rw [← Real.rpow_add hx0]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [scaleSlack, Payment.dyadicSlack, DITail.omega])

end
end Erdos287.ClassicalDI.TypeI
