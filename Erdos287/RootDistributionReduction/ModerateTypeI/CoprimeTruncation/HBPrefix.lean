import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.GammaFamily

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem hb_productPairDomain_abs_sum (Q : Finset ℕ) (U j : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (F : ℕ → ℝ) :
    (∑ p ∈ productPairDomain Q, ‖(hbBoxLeft U j box selection p.1 : ℂ)‖ *
      ‖(hbBoxRight U j box selection p.2 : ℂ)‖ * F (p.1 * p.2)) =
      ∑ m ∈ Q, hbProductAbsoluteWeight U j box selection m * F m := by
  have hdis : (Q : Set ℕ).Pairwise (fun m n ↦ Disjoint m.divisorsAntidiagonal n.divisorsAntidiagonal) := by
    intro m hm n hn hmn
    apply disjoint_left.mpr
    intro p hpm hpn
    exact hmn ((Nat.mem_divisorsAntidiagonal.mp hpm).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hpn).1)
  have he : (∑ p ∈ productPairDomain Q, ‖(hbBoxLeft U j box selection p.1 : ℂ)‖ *
      ‖(hbBoxRight U j box selection p.2 : ℂ)‖ * F (p.1 * p.2)) =
      ∑ m ∈ Q, ∑ p ∈ m.divisorsAntidiagonal,
        ‖(hbBoxLeft U j box selection p.1 : ℂ)‖ * ‖(hbBoxRight U j box selection p.2 : ℂ)‖ * F (p.1 * p.2) := by
    have hset : @Finset.biUnion ℕ (ℕ × ℕ) (Classical.decEq _) Q Nat.divisorsAntidiagonal = productPairDomain Q := by
      ext p
      simp only [productPairDomain, mem_biUnion]
    have ht := sum_biUnion (s := Q) (t := Nat.divisorsAntidiagonal) (f := fun p : ℕ × ℕ ↦
      ‖(hbBoxLeft U j box selection p.1 : ℂ)‖ * ‖(hbBoxRight U j box selection p.2 : ℂ)‖ * F (p.1 * p.2)) hdis
    rw [hset] at ht
    exact ht
  rw [he]
  apply sum_congr rfl
  intro m hm
  rw [hbProductAbsoluteWeight, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]

attribute [local irreducible] sieveDimension M26

def unitWFCoprimeHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ :=
  ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
    (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
      (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
        unitWFCoprimePoint A e N hN f g P T S (p.1 * p.2)

def unitWFCoprimePrefixHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ :=
  ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
    (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
      (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
        unitWFCoprimePrefixPoint A e N hN f g P T S K D (p.1 * p.2)

theorem unitWFCoprimeHBBox_prefix_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2))
    (R X Y : ℕ) (hYR : Y ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 10 * N)
    (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length (A.primeForm (e (.inl 0)) R)) :
    ‖unitWFCoprimeHBBox A e N hN f g P ⌊U⌋₊ ⌊V⌋₊ σ block j box X Y -
      unitWFCoprimePrefixHBBox A e N hN f g P ⌊U⌋₊ ⌊V⌋₊ ⌊N ^ typeISmoothingExponent⌋₊
        ⌊N ^ (3 / 10 : ℝ)⌋₊ σ block j box X Y‖ ≤ N ^ (1 - typeISmoothingExponent / 4) := by
  classical
  let F : ℕ → ℝ := fun m ↦ ‖unitWFCoprimePoint A e N hN f g P ⌊U⌋₊ ⌊V⌋₊ m -
    unitWFCoprimePrefixPoint A e N hN f g P ⌊U⌋₊ ⌊V⌋₊ ⌊N ^ typeISmoothingExponent⌋₊ ⌊N ^ (3 / 10 : ℝ)⌋₊ m‖
  have hsub : dyadicSlice (Ioc X Y) block ⊆ Icc 1 Y := by
    intro m hm
    have hh := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega, hh.2⟩
  unfold unitWFCoprimeHBBox unitWFCoprimePrefixHBBox
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        ‖(hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ)‖ *
          ‖(hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ)‖ * F (p.1 * p.2) := by
      apply sum_congr rfl
      intro p hp
      rw [← mul_sub, norm_mul, norm_mul]
    _ = ∑ m ∈ dyadicSlice (Ioc X Y) block,
        hbProductAbsoluteWeight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) m * F m :=
      hb_productPairDomain_abs_sum _ _ _ _ _ _
    _ ≤ ∑ m ∈ Icc 1 Y,
        hbProductAbsoluteWeight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) m * F m :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ mul_nonneg
        (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    _ ≤ _ := actual_HB_WF_source_coprime_prefix_error_M26 A e hD hN f g hf hg P U V hU hV hUV
      Y R hYR hRN (dyadicHBCutoff block) j hj hj4 box hbox (hbBoxOuterSelection σ block j box)

end

end Erdos287.PairPrimeMoment
