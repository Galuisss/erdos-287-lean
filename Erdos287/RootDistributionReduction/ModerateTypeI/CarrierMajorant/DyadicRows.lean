import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.HBCauchy
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.GammaPairs

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

theorem sum_dyadic_full_intervals (K : ℕ) (F : ℕ → ℂ) (hF : ∀ n, K < n → F n = 0) :
    (∑ n ∈ Icc 1 K, F n) =
      ∑ b ∈ dyadicSlices (Icc 1 K), ∑ n ∈ Ico (2 ^ b) (2 ^ (b + 1)), F n := by
  classical
  rw [sum_dyadicSlice_eq]
  apply sum_congr rfl
  intro b hb
  have hs : dyadicSlice (Icc 1 K) b ⊆ Ico (2 ^ b) (2 ^ (b + 1)) := by
    intro n hn
    have hm := mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hm.1).1; omega
    have he : Nat.log 2 n = b := hm.2
    exact mem_Ico.mpr ((Nat.log_eq_iff (Or.inr ⟨by norm_num, hn0⟩)).mp he)
  apply sum_subset hs
  intro n hn hnot
  apply hF
  by_contra hle
  have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn).1; have := Nat.two_pow_pos b; omega
  apply hnot
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hn0⟩)).mpr (mem_Ico.mp hn)

theorem sum_dyadic_full_rectangles (K Y : ℕ) (F : ℕ → ℕ → ℂ)
    (hS : ∀ s, K < s → ∀ u, F s u = 0) (hU : ∀ u, Y < u → ∀ s, F s u = 0) :
    (∑ s ∈ Icc 1 K, ∑ u ∈ Icc 1 Y, F s u) =
      ∑ d ∈ dyadicSlices (Icc 1 K), ∑ c ∈ dyadicSlices (Icc 1 Y),
        ∑ s ∈ Ico (2 ^ d) (2 ^ (d + 1)), ∑ u ∈ Ico (2 ^ c) (2 ^ (c + 1)), F s u := by
  rw [sum_dyadic_full_intervals K _ (by intro s hs; exact sum_eq_zero fun u hu ↦ hS s hs u)]
  apply sum_congr rfl
  intro d hd
  calc
    _ = ∑ s ∈ Ico (2 ^ d) (2 ^ (d + 1)), ∑ c ∈ dyadicSlices (Icc 1 Y),
        ∑ u ∈ Ico (2 ^ c) (2 ^ (c + 1)), F s u := by
      exact sum_congr rfl fun s hs ↦ sum_dyadic_full_intervals Y (F s) (fun u hu ↦ hU u hu s)
    _ = _ := sum_comm

attribute [local irreducible] sieveDimension M26 DICutoff.order
set_option linter.constructorNameAsVariable false

theorem actualAuxUnitShortRow_sharp_zero_of_large_u {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T : Finset ℕ) (β : ℕ → ℂ) (short u X Y block : ℕ) (hu : Y < u) :
    actualAuxUnitShortRow A e N hN f S T (Icc 1 Y)
      (fun v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then β v else 0) short u = 0 := by
  classical
  rw [actualAuxUnitShortRow_eq_sum]
  apply sum_eq_zero
  intro v hv
  have huv : u ≤ u * v := by simpa only [mul_one] using Nat.mul_le_mul_left u (mem_Icc.mp hv).1
  have hn : u * v ∉ dyadicSlice (Ioc X Y) block := by
    intro hh
    exact (not_le_of_gt (hu.trans_le huv)) (mem_Ioc.mp (mem_filter.mp hh).1).2
  rw [ite_eq_right hn, zero_mul]

theorem actualBeyondBVRows_eq_dyadic_blocks {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (f g : ArithmeticFunction ℂ) (U V : ℝ) (hg : ∀ s, g s ≠ 0 → (s : ℝ) ≤ V) :
    (∑ s ∈ Icc 1 ⌊V⌋₊, squarefreeArithmeticFactor g s * ∑ u ∈ Icc 1 Y,
      (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) *
        actualAuxUnitShortRow A e N hN
          (rootShortFactor (unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
            (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux) f s)
          {aux} (Icc 1 ⌊U⌋₊) (Icc 1 Y)
          (fun v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
            (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) else 0) s u) =
      ∑ d ∈ dyadicSlices (Icc 1 ⌊V⌋₊), ∑ c ∈ dyadicSlices (Icc 1 Y),
        actualBeyondBVRowBlock A e N hN auxBlock mainBlock aux (dyadicHBCutoff block) j box
          (hbBoxOuterSelection σ block j box) c d f g (Icc 1 ⌊U⌋₊) (Icc 1 Y)
          (fun u v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
            (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) else 0) := by
  classical
  simp only [mul_sum, ← mul_assoc]
  rw [sum_dyadic_full_rectangles]
  · apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro c hc
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro u hu
    have he : dyadicArithmeticFactor
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box)) c u =
        hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u := ite_eq_left hu
    rw [he]
  · intro s hs u
    have hz : g s = 0 := by
      by_contra hn
      exact (not_le_of_gt hs) (Nat.le_floor (hg s hn))
    simp only [squarefreeArithmeticFactor_apply, hz, ite_self, zero_mul]
  · intro u hu s
    rw [actualAuxUnitShortRow_sharp_zero_of_large_u A e N hN _ _ _ _ s u X Y block hu, mul_zero]

theorem gammaBeyondBVHBBox_eq_WFBlocks_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (auxBlock mainBlock : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) :
    ∃ f g : RosserFourierIndex N → ArithmeticFunction ℂ,
      (∀ a, actualFamilyWeight A e N hN L R a * actualRhoCoefficient A N = f a * g a ∧
        (∀ r, f a r ≠ 0 → (r : ℝ) ≤ U) ∧ (∀ s, g a s ≠ 0 → (s : ℝ) ≤ V) ∧
        (∀ r, ‖f a r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) ∧
        (∀ s, ‖g a s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))) ∧
      gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
        ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) σ block j box X Y =
        ∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a *
          ∑ aux ∈ ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
            (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)).image Prod.snd,
            ∑ d ∈ dyadicSlices (Icc 1 ⌊V⌋₊), ∑ c ∈ dyadicSlices (Icc 1 Y),
              actualBeyondBVRowBlock A e N hN auxBlock mainBlock aux (dyadicHBCutoff block) j box
                (hbBoxOuterSelection σ block j box) c d (f a) (g a) (Icc 1 ⌊U⌋₊) (Icc 1 Y)
                (fun u v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
                  (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) else 0) := by
  classical
  obtain ⟨f, g, hfg, hΓ⟩ := gammaUnitHBBoxOnPairs_auxRows_M26 A e N hN L R
    ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
      (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin))
    (by
      intro p hp
      exact (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).1)
    σ block j box X Y U V hU hV hUV
  refine ⟨f, g, hfg, hΓ.trans ?_⟩
  apply sum_congr rfl
  intro a ha
  apply congrArg (fun z : ℂ ↦ rosserFamilyCoefficient (N := N) (largeRosserLevel N) a * z)
  apply sum_congr rfl
  intro aux haux
  exact actualBeyondBVRows_eq_dyadic_blocks A e N hN auxBlock mainBlock aux σ block j box X Y
    (f a) (g a) U V (hfg a).2.2.1

end

end Erdos287.PairPrimeMoment
