import Erdos287.ClassicalDI.TypeI.Geometry.ActiveCell
import Erdos287.ClassicalDI.TypeI.Gram.IntervalPaid

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

namespace ActiveCellGeometry

variable {n : ℕ} {A : IntegerTemplate sieveDimension} {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension}
  {N x ρ m Y : ℝ} {auxBlock mainBlock d R₀ C₀ bv block j : ℕ} {Prime : Finset ℕ} {σ₀ : ℝ}
  {box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ}
  (G : ActiveCellGeometry A e N x auxBlock mainBlock ρ m d R₀ C₀ bv Prime σ₀ block j box Y)

include G in
theorem cutoff_floor_le_square : (⌊Y⌋₊ : ℝ) ≤ x ^ (2 : ℕ) := by
  have hN0 := Threshold.pos_of_quarter_le G.threshold
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le G.threshold)).le
  have hx1 := hN1.trans G.larger_scale
  have hm0 : 0 ≤ m := by
    have hs := (groupable G.region.toBlock).1
    have hh := G.region.m_lower
    norm_num [Payment.dyadicSlack] at hh
    linarith only [hs, hh]
  have hM1 : 1 ≤ x ^ m := Real.one_le_rpow hx1 hm0
  apply (Nat.floor_le G.height_nonneg).trans
  apply G.height_cap.trans
  apply (firstPairCutoff_size_M0 A e G.template_bound G.threshold G.larger_scale G.relative_scale
    hM1 auxBlock mainBlock G.region.toBlock).trans
  apply (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (3 / 5 : ℝ) ≤ (2 : ℕ))).trans
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ hN0.le G.larger_scale 2

theorem interval_paid (f g : ArithmeticFunction ℂ)
    (hf : ∀ k, ‖f k‖ ≤ (k.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ k, ‖g k‖ ≤ (k.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (β : ℕ → ℂ) (twist : ℝ) (L U : ℕ → ℕ) (R C V : Finset ℕ)
    (hR : R ⊆ Ico R₀ (2 * R₀)) (hC : C ⊆ Ico C₀ (2 * C₀))
    (hV : V ⊆ Ico (2 ^ bv) (2 ^ (bv + 1)))
    (hCN : ∀ c ∈ C, ((d * c : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hβ : ∀ v ∈ V, ‖β v‖ ≤ N ^ (2 * DITail.omega))
    (hRN : ∀ r ∈ R, ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hLU : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le G.threshold)) auxBlock,
      L a.val ≤ U a.val)
    (hUN : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le G.threshold)) auxBlock,
      (U a.val : ℝ) ≤ N ^ (3 : ℕ)) :
    x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) *
      ‖actualFirstIntervalBlock A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le G.threshold))
        f g auxBlock d β (x ^ m) twist Y L U R C V‖ ≤
      x * (1 + |twist|) ^ (16 : ℕ) * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11) := by
  have hx := G.threshold.trans G.larger_scale
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hC0 : (0 : ℝ) < C₀ := by exact_mod_cast G.short_pos
  have hD0 : 0 < (2 : ℝ) ^ bv := by positivity
  have hcNat : C.card ≤ C₀ := by
    apply (card_le_card hC).trans_eq
    simp only [Nat.card_Ico]
    omega
  have hvNat : V.card ≤ 2 ^ bv := by
    apply (card_le_card hV).trans_eq
    simp only [Nat.card_Ico, pow_succ]
    omega
  have hQ : (2 : ℝ) ^ auxBlock ≤ Gram.gramLengthCost x * x ^ dyadicLabelExponent x auxBlock := by
    rw [rpow_dyadicLabelExponent (lt_of_lt_of_le
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le G.threshold)) G.larger_scale)]
    exact le_mul_of_one_le_left (by positivity) (Gram.gramLengthCost_one_le hx1)
  apply Gram.actualFirstIntervalBlock_paid_M0 A e G.threshold hx G.region G.moderate f g hf hg
    auxBlock d R₀ G.divisor_pos β (x ^ m) twist Y (firstAuxModulusCap A e auxBlock)
    (Real.rpow_pos_of_pos hx0 m) L U R C V
    (fun c hc => ⟨G.short_pos.trans_le (mem_Ico.mp (hC hc)).1, hCN c hc⟩)
    (by simpa only [DITail.omega, mul_one_div] using hβ) hLU hUN hRN G.scales
    (fun negative b hb => G.native negative hb R C V hR hC hV)
    (fun a => firstAuxModulusCap_bounds A e N _ auxBlock a)
    C₀ ((2 : ℝ) ^ bv) hC0 hD0 (fun negative b hb => G.scales_short negative b)
    (fun negative b hb => G.scales_free negative b)
    ((by exact_mod_cast hcNat : (C.card : ℝ) ≤ C₀).trans (by linarith))
    ((by exact_mod_cast hvNat : (V.card : ℝ) ≤ (2 : ℝ) ^ bv).trans (by linarith))
    hQ rfl (fun negative b hb => G.lengths negative hb) G.larger_scale G.cutoff_floor_le_square

end ActiveCellGeometry
end
end Erdos287.ClassicalDI.TypeI
