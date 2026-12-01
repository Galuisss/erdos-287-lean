import Erdos287.ClassicalDI.TypeI.Outer.Integral
import Erdos287.ClassicalDI.TypeI.TransitionGain

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension DICutoff.order

private theorem finite_triple_bound {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (F : α → β → γ → ℝ) (Z : ℝ) (hF : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, F a b c ≤ Z) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c) ≤ (A.card : ℝ) * B.card * C.card * Z := by
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, Z := sum_le_sum fun a ha =>
      sum_le_sum fun b hb => sum_le_sum fun c hc => hF a ha b hb c hc
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem outerIntervalSum_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (auxBlock mainBlock T S D Y : ℕ) (V : Finset ℕ) (hV : V ⊆ Icc 1 Y) (β : ℕ → ℂ)
    (hT : (T : ℝ) ≤ N ^ (10 : ℕ)) (hS : (S : ℝ) ≤ N ^ (10 : ℕ)) (hY : (Y : ℝ) ≤ N ^ (10 : ℕ))
    (M H B : ℝ) (hB : 0 ≤ B) (p : ℝ × ℝ)
    (hLocal : ∀ d ∈ (Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊),
      ∀ br ∈ dyadicSlices ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)),
      ∀ bc ∈ dyadicSlices ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)),
      ∀ bv ∈ dyadicSlices (V.filter (fun v => β v ≠ 0)),
      ‖actualFirstIntervalBlock A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        f g auxBlock d (outerLogTwist β p.2) M (2 * Real.pi * (p.1 - p.2)) H
        (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock)
        (dyadicSlice ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)) br)
        (dyadicSlice ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)) bc)
        (dyadicSlice (V.filter (fun v => β v ≠ 0)) bv)‖ ≤
          B * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ)) :
    outerIntervalSum A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
      auxBlock mainBlock T S ⌊N ^ typeISmoothingExponent⌋₊ D V β M H p ≤
        N ^ (typeISmoothingExponent + 3 * DITail.omega) * B *
          (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hd (d : ℕ) :
      ((dyadicSlices ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0))).card : ℝ) *
        (dyadicSlices ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0))).card *
        (dyadicSlices (V.filter (fun v => β v ≠ 0))).card ≤ N ^ (3 * DITail.omega) := by
    have hh := firstDyadic_counts_M0 hN
      ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0))
      ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0))
      (V.filter (fun v => β v ≠ 0)) T S Y (by
        intro r hr
        have hh := mem_Icc.mp (mem_filter.mp hr).1
        exact mem_Icc.mpr ⟨hh.1, hh.2.trans (Nat.div_le_self _ _)⟩) (by
        intro c hc
        have hh := mem_Icc.mp (mem_filter.mp hc).1
        exact mem_Icc.mpr ⟨hh.1, hh.2.trans (Nat.div_le_self _ _)⟩)
      ((filter_subset _ _).trans hV) hT hS hY
    simpa only [show (3 : ℝ) / (10 : ℝ) ^ 18 = 3 * DITail.omega by norm_num [DITail.omega]] using hh
  unfold outerIntervalSum
  calc
    _ ≤ ∑ d ∈ (Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊),
        N ^ (3 * DITail.omega) * (B * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ)) := by
      apply sum_le_sum
      intro d hmem
      exact (finite_triple_bound _ _ _ _ _ (hLocal d hmem)).trans
        (mul_le_mul_of_nonneg_right (hd d) (mul_nonneg hB (by positivity)))
    _ = (((Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊)).card : ℝ) *
        (N ^ (3 * DITail.omega) * (B * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ))) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ typeISmoothingExponent *
        (N ^ (3 * DITail.omega) * (B * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ))) :=
      mul_le_mul_of_nonneg_right (firstPrefix_count_M0 hN D) (by positivity)
    _ = _ := by rw [Real.rpow_add hN0]; ring

theorem actualFirstPrefixPrincipal_outer_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (auxBlock mainBlock T S D Y : ℕ) (V : Finset ℕ) (hV : V ⊆ Icc 1 Y) (β : ℕ → ℂ)
    (hT : (T : ℝ) ≤ N ^ (10 : ℕ)) (hS : (S : ℝ) ≤ N ^ (10 : ℕ)) (hY : (Y : ℝ) ≤ N ^ (10 : ℕ))
    (ψ : ℕ → 𝓢(ℝ, ℂ)) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M H B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hψ : ∀ v ∈ V, ∀ u : ℝ, ψ v u = DICutoff.schwartzPhi DICutoff.order (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v))))
    (hLocal : ∀ p : ℝ × ℝ,
      ∀ d ∈ (Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊),
      ∀ br ∈ dyadicSlices ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)),
      ∀ bc ∈ dyadicSlices ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)),
      ∀ bv ∈ dyadicSlices (V.filter (fun v => β v ≠ 0)),
      ‖actualFirstIntervalBlock A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        f g auxBlock d (outerLogTwist β p.2) M (2 * Real.pi * (p.1 - p.2)) H
        (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock)
        (dyadicSlice ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)) br)
        (dyadicSlice ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)) bc)
        (dyadicSlice (V.filter (fun v => β v ≠ 0)) bv)‖ ≤
          B * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ)) :
    ‖actualFirstPrefixPrincipal A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
      (actualTypeIPairCarrier e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock mainBlock)
      T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ (fun _ => H)‖ ≤
        N ^ (typeISmoothingExponent + 3 * DITail.omega) * B *
          (∫ p : ℝ × ℝ, FirstPoisson.jointWeight 16 g₁ g₂ p.1 p.2 ∂(volume.prod volume)) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  apply (actualFirstPrefixPrincipal_norm_interval_integral A e N _ f g auxBlock mainBlock T S
    ⌊N ^ typeISmoothingExponent⌋₊ D V (fun v hv => (mem_Icc.mp (hV hv)).1) β ψ H g₁ g₂ hM hψ).trans
  calc
    _ ≤ ∫ p : ℝ × ℝ, (N ^ (typeISmoothingExponent + 3 * DITail.omega) * B) *
        FirstPoisson.jointWeight 16 g₁ g₂ p.1 p.2 ∂(volume.prod volume) := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun p => by unfold outerIntervalSum; positivity)
        ((FirstPoisson.jointWeight_integrable 16 g₁ g₂).const_mul _)
      apply Filter.Eventually.of_forall
      intro p
      have hh := mul_le_mul_of_nonneg_left
        (outerIntervalSum_bound_M0 A e hN f g auxBlock mainBlock T S D Y V hV β hT hS hY M H B hB p (hLocal p))
        (mul_nonneg (norm_nonneg ((𝓕 g₁) p.1)) (norm_nonneg ((𝓕 g₂) p.2)))
      convert hh using 1 <;> unfold FirstPoisson.jointWeight <;> ring
    _ = _ := integral_const_mul _ _

end
end Erdos287.ClassicalDI.TypeI
