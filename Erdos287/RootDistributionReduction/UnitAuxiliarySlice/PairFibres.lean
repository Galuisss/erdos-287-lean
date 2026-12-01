import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.SharpRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

/-- The literal q-fibre of a finite (q,aux) carrier. -/
def unitPairMainFibre (P : Finset (ℕ × ℕ)) (aux : ℕ) : Finset ℕ := by
  classical
  exact (P.filter (fun p ↦ p.2 = aux)).image Prod.fst

theorem mem_unitPairMainFibre (P : Finset (ℕ × ℕ)) (aux q : ℕ) :
    q ∈ unitPairMainFibre P aux ↔ (q, aux) ∈ P := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp, hq⟩ := mem_image.mp h
    have he : p = (q, aux) := Prod.ext hq (mem_filter.mp hp).2
    simpa only [he] using (mem_filter.mp hp).1
  · intro h
    exact mem_image.mpr ⟨(q, aux), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem sum_unitPairMainFibres (P : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℂ) :
    ∑ p ∈ P, F p = ∑ aux ∈ P.image Prod.snd, ∑ q ∈ unitPairMainFibre P aux, F (q, aux) := by
  classical
  have hmap : ∀ p ∈ P, p.2 ∈ P.image Prod.snd := fun p hp ↦ mem_image_of_mem Prod.snd hp
  have he := (sum_fiberwise_of_maps_to hmap F).symm
  apply he.trans
  apply sum_congr rfl
  intro aux haux
  unfold unitPairMainFibre
  have hinj : Set.InjOn Prod.fst (↑(P.filter (fun p ↦ p.2 = aux)) : Set (ℕ × ℕ)) := by
    intro p hp t ht hpt
    exact Prod.ext hpt ((mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm)
  rw [sum_image hinj]
  apply sum_congr rfl
  intro p hp
  exact congrArg F (Prod.ext rfl (mem_filter.mp hp).2)

def unitPairKernel (P : Finset (ℕ × ℕ)) (K : ℕ → ℕ → ℂ) (q : ℕ) : ℂ := by
  classical
  exact ∑ p ∈ P.filter (fun p ↦ p.1 = q), K q p.2

/-- Exact finite regrouping of the coupled pair cutoff. -/
theorem weighted_unitPairKernel_eq_fibres (P : Finset (ℕ × ℕ)) (K : ℕ → ℕ → ℂ)
    (w : ℕ → ℂ) :
    (∑ q ∈ P.image Prod.fst, w q * unitPairKernel P K q) =
      ∑ aux ∈ P.image Prod.snd, ∑ q ∈ unitPairMainFibre P aux, w q * K q aux := by
  classical
  calc
    _ = ∑ q ∈ P.image Prod.fst, ∑ p ∈ P.filter (fun p ↦ p.1 = q), w p.1 * K p.1 p.2 := by
      simp only [unitPairKernel, mul_sum]
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ P, w p.1 * K p.1 p.2 :=
      sum_fiberwise_of_maps_to (fun p hp ↦ mem_image_of_mem Prod.fst hp) _
    _ = _ := sum_unitPairMainFibres P (fun p ↦ w p.1 * K p.1 p.2)

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitPairMainFibre_subset (P : Finset (ℕ × ℕ)) (Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.1 ∈ Q) (aux : ℕ) : unitPairMainFibre P aux ⊆ Q := by
  intro q hq
  exact hP (q, aux) ((mem_unitPairMainFibre P aux q).mp hq)

theorem unitPair_auxiliary_card_M26 {n : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.2 ∈ retainedLabelCarrier
      (SinglePrimeMoment.sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) :
    ((P.image Prod.snd).card : ℝ) ≤ N ^ (2 * sieveDelta) := by
  classical
  apply le_trans _ (actual_retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN))
  have hs : P.image Prod.snd ⊆ retainedLabelCarrier
      (SinglePrimeMoment.sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support := by
    intro aux haux
    obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
    exact hP p hp
  exact_mod_cast card_le_card hs

theorem finite_auxiliary_cauchy (S : Finset ℕ) (F : ℕ → ℂ) :
    ‖∑ aux ∈ S, F aux‖ ^ 2 ≤ (S.card : ℝ) * ∑ aux ∈ S, ‖F aux‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S F) 2).trans
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun aux ↦ ‖F aux‖)

theorem unitPair_auxiliary_cauchy_M26 {n : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.2 ∈ retainedLabelCarrier
      (SinglePrimeMoment.sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (F : ℕ → ℂ) :
    ‖∑ aux ∈ P.image Prod.snd, F aux‖ ^ 2 ≤
      N ^ (2 * sieveDelta) * ∑ aux ∈ P.image Prod.snd, ‖F aux‖ ^ 2 :=
  (finite_auxiliary_cauchy _ F).trans (mul_le_mul_of_nonneg_right
    (unitPair_auxiliary_card_M26 e hN P hP) (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- The actual pair cutoff, including a BV complement, is retained in
Q_aux through convolution and the original sharp HB product boundary. -/
theorem unitPairKernel_convolution_eq_auxRows {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, Squarefree p.1)
    (f g : ArithmeticFunction ℂ) (U V : ℝ)
    (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ U) (hg : ∀ s, g s ≠ 0 → (s : ℝ) ≤ V)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    weightedRemainder (P.image Prod.fst)
      (unitPairKernel P (fun q aux ↦ unitHBRootKernel A e N hN q aux σ block j box X Y)) (f * g) =
      ∑ aux ∈ P.image Prod.snd, ∑ short ∈ Icc 1 ⌊V⌋₊, squarefreeArithmeticFactor g short *
        ∑ u ∈ Icc 1 Y,
          (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) *
            actualAuxUnitShortRow A e N hN (rootShortFactor (unitPairMainFibre P aux) f short)
              {aux} (Icc 1 ⌊U⌋₊) (Icc 1 Y)
              (fun v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
                (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)
                else 0) short u := by
  classical
  unfold weightedRemainder
  rw [weighted_unitPairKernel_eq_fibres]
  apply sum_congr rfl
  intro aux haux
  have hsf : (unitPairMainFibre P aux).filter Squarefree = unitPairMainFibre P aux := by
    apply filter_eq_self.mpr
    intro q hq
    exact hP (q, aux) ((mem_unitPairMainFibre P aux q).mp hq)
  have hc := weightedRemainder_squarefree_convolution_bounded (unitPairMainFibre P aux)
    (fun q ↦ unitHBRootKernel A e N hN q aux σ block j box X Y) f g U V hf hg
  rw [hsf] at hc
  apply hc.trans
  apply sum_congr rfl
  intro short hshort
  apply congrArg (fun z ↦ squarefreeArithmeticFactor g short * z)
  simpa only [sum_singleton] using unitAuxHBKernel_mul_eq_sharp_rows A e N hN
    (rootShortFactor (unitPairMainFibre P aux) f short) {aux} (Icc 1 ⌊U⌋₊) short σ block j box X Y

end

end Erdos287.PairPrimeMoment
