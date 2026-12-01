import Erdos287.RootDistributionReduction.HBBilinear

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

def hbTypeISelection (σ : ℝ) (b j : ℕ) (ds : List ℕ) : Prop :=
  ∃ i : Fin ds.length, j ≤ i.val ∧ σ ≤ HeathBrown.factorExponent (FactorableUpper.dyadicUpper b) ds i

def hbTypeIISelection (σ : ℝ) (b : ℕ) (ds : List ℕ) : Prop :=
  ∃ t : Finset (Fin ds.length),
    1 - 3 * σ - HeathBrown.dyadicError (FactorableUpper.dyadicUpper b) ≤
      ∑ i ∈ t, HeathBrown.factorExponent (FactorableUpper.dyadicUpper b) ds i ∧
    (∑ i ∈ t, HeathBrown.factorExponent (FactorableUpper.dyadicUpper b) ds i) ≤
      1 / 4 + HeathBrown.dyadicError (FactorableUpper.dyadicUpper b)

def hbGroupingSelection (σ : ℝ) (b j : ℕ) : HBSelection := fun ds ↦ by
  classical
  exact if hI : hbTypeISelection σ b j ds then {Classical.choose hI} else
    if hII : hbTypeIISelection σ b ds then Classical.choose hII else ∅

theorem hbGroupingSelection_spec {s : Finset ℕ} {b j m : ℕ} {ds : List ℕ} {σ : ℝ}
    (hσ : 7 / 24 ≤ σ) (hj : 1 ≤ j) (hm : m ∈ dyadicSlice s b)
    (hds : ds ∈ HeathBrown.factorizations (2 * j) m)
    (hterm : (List.zipWith (fun f d ↦ f d) (HeathBrown.factors (dyadicHBCutoff b) j) ds).prod ≠ 0) :
    (∃ i : Fin ds.length, hbGroupingSelection σ b j ds = {i} ∧ j ≤ i.val ∧
      σ ≤ HeathBrown.factorExponent (FactorableUpper.dyadicUpper b) ds i) ∨
      (1 - 3 * σ - HeathBrown.dyadicError (FactorableUpper.dyadicUpper b) ≤
        ∑ i ∈ hbGroupingSelection σ b j ds, HeathBrown.factorExponent (FactorableUpper.dyadicUpper b) ds i) ∧
      (∑ i ∈ hbGroupingSelection σ b j ds, HeathBrown.factorExponent (FactorableUpper.dyadicUpper b) ds i) ≤
        1 / 4 + HeathBrown.dyadicError (FactorableUpper.dyadicUpper b) := by
  classical
  have hsplit := dyadicBlock_typeI_or_typeII hσ hj hm hds hterm
  by_cases hI : hbTypeISelection σ b j ds
  · left
    refine ⟨Classical.choose hI, ?_, (Classical.choose_spec hI).1, (Classical.choose_spec hI).2⟩
    simp only [hbGroupingSelection, dite_eq_left hI]
  · have hII : hbTypeIISelection σ b ds := hsplit.resolve_left hI
    right
    simpa only [hbGroupingSelection, dite_eq_right hI, dite_eq_left hII] using Classical.choose_spec hII

def hbCongruenceBilinear (s : Finset ℕ) (b j : ℕ) (selection : HBSelection) (q a : ℕ) : ℂ :=
  ∑ u ∈ Finset.Icc 1 (s.sup id), ∑ v ∈ Finset.Icc 1 (s.sup id),
    if u * v ≡ a [MOD q] then hbGroupedCoefficient s b j selection u v else 0

def vonMangoldtProgressionPrefix (X Y q a : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioc X Y, if m ≡ a [MOD q] then (ArithmeticFunction.vonMangoldt m : ℂ) else 0

/-- The exact Λ progression is a finite family of actual HB bilinear congruence
sums, with the Type I/II grouping specified for every active tuple. -/
theorem vonMangoldtProgressionPrefix_eq_HB_bilinear (X Y q a : ℕ) (σ : ℝ) :
    vonMangoldtProgressionPrefix X Y q a =
      ∑ b ∈ dyadicSlices (Finset.Ioc X Y),
        (4 * hbCongruenceBilinear (Finset.Ioc X Y) b 1 (hbGroupingSelection σ b 1) q a -
          6 * hbCongruenceBilinear (Finset.Ioc X Y) b 2 (hbGroupingSelection σ b 2) q a +
          4 * hbCongruenceBilinear (Finset.Ioc X Y) b 3 (hbGroupingSelection σ b 3) q a -
          hbCongruenceBilinear (Finset.Ioc X Y) b 4 (hbGroupingSelection σ b 4) q a) := by
  classical
  have he : vonMangoldtProgressionPrefix X Y q a =
      ∑ m ∈ Finset.Ioc X Y, (ArithmeticFunction.vonMangoldt m : ℂ) *
        (if m ≡ a [MOD q] then 1 else 0) := by
    unfold vonMangoldtProgressionPrefix
    simp only [mul_ite, mul_one, mul_zero]
  rw [he, mangoldt_dyadic_identity]
  apply Finset.sum_congr rfl
  intro b hb
  rw [dyadicFactorBlock_eq_congruence_bilinear _ _ _ (hbGroupingSelection σ b 1),
    dyadicFactorBlock_eq_congruence_bilinear _ _ _ (hbGroupingSelection σ b 2),
    dyadicFactorBlock_eq_congruence_bilinear _ _ _ (hbGroupingSelection σ b 3),
    dyadicFactorBlock_eq_congruence_bilinear _ _ _ (hbGroupingSelection σ b 4)]
  rfl

def divisorRootVonMangoldtPrefix {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (L R q : ℕ) (d f : Fin k → ℕ) : ℂ :=
  if rootCRTCompatible A U j d f q then
    vonMangoldtProgressionPrefix (A.primeForm i L) (A.primeForm i R)
      (primeModulus A U i (addSiftingDivisor d j q) f)
      (A.primeForm i (rootCRTResidue A U j d f q)) else 0

theorem divisorRootTest_vonMangoldt {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (L R q : ℕ) (d f : Fin k → ℕ) :
    (divisorRootTest A U j (Finset.Ioc L R) q d f
      (fun r ↦ ArithmeticFunction.vonMangoldt (A.primeForm i r)) : ℂ) =
        divisorRootVonMangoldtPrefix A U i j L R q d f := by
  classical
  rw [divisorRootTest_eq_progression]
  unfold divisorRootVonMangoldtPrefix vonMangoldtProgressionPrefix
  split_ifs <;> simp only [Complex.ofReal_zero, complex_finset_sum, apply_ite]

/-- This identity retains each original divisor tuple, its enlarged CRT modulus,
its actual root, and every HB grouping coefficient. -/
theorem divisorRootVonMangoldtPrefix_eq_bilinear {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (L R q : ℕ) (d f : Fin k → ℕ) (σ : ℝ) :
    divisorRootVonMangoldtPrefix A U i j L R q d f =
      if rootCRTCompatible A U j d f q then
        ∑ b ∈ dyadicSlices (Finset.Ioc (A.primeForm i L) (A.primeForm i R)),
          let s := Finset.Ioc (A.primeForm i L) (A.primeForm i R)
          let Q := primeModulus A U i (addSiftingDivisor d j q) f
          let a := A.primeForm i (rootCRTResidue A U j d f q)
          4 * hbCongruenceBilinear s b 1 (hbGroupingSelection σ b 1) Q a -
            6 * hbCongruenceBilinear s b 2 (hbGroupingSelection σ b 2) Q a +
            4 * hbCongruenceBilinear s b 3 (hbGroupingSelection σ b 3) Q a -
            hbCongruenceBilinear s b 4 (hbGroupingSelection σ b 4) Q a
      else 0 := by
  classical
  unfold divisorRootVonMangoldtPrefix
  split_ifs
  · exact vonMangoldtProgressionPrefix_eq_HB_bilinear _ _ _ _ σ
  · rfl

end

end Erdos287.PairPrimeMoment
