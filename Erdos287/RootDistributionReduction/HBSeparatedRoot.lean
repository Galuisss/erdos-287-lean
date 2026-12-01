import Erdos287.RootDistributionReduction.HBBoxLengths

namespace Erdos287.PairPrimeMoment

noncomputable section

def hbSeparatedCongruenceBlock (s : Finset ℕ) (b j : ℕ) (σ : ℝ) (q a : ℕ) : ℂ :=
  ∑ box ∈ activeFactorBoxes s b j,
    ∑ p ∈ productPairDomain (dyadicSlice s b),
      if p.1 * p.2 ≡ a [MOD q] then
        (hbBoxLeft (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) p.1 : ℂ) *
          (hbBoxRight (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) p.2 : ℂ) else 0

theorem dyadicFactorBlock_eq_separated_congruence (s : Finset ℕ) (b j : ℕ) (hj : 1 ≤ j)
    (σ : ℝ) (q a : ℕ) :
    dyadicFactorBlock s (fun m ↦ if m ≡ a [MOD q] then 1 else 0) b j = hbSeparatedCongruenceBlock s b j σ q a := by
  classical
  rw [dyadicFactorBlock_eq_active_separated_boxes s _ b j hj σ]
  simp only [hbSeparatedCongruenceBlock, mul_ite, mul_one, mul_zero]

theorem vonMangoldtProgressionPrefix_eq_separated_HB (X Y q a : ℕ) (σ : ℝ) :
    vonMangoldtProgressionPrefix X Y q a =
      ∑ b ∈ dyadicSlices (Finset.Ioc X Y),
        (4 * hbSeparatedCongruenceBlock (Finset.Ioc X Y) b 1 σ q a -
          6 * hbSeparatedCongruenceBlock (Finset.Ioc X Y) b 2 σ q a +
          4 * hbSeparatedCongruenceBlock (Finset.Ioc X Y) b 3 σ q a -
          hbSeparatedCongruenceBlock (Finset.Ioc X Y) b 4 σ q a) := by
  classical
  have he : vonMangoldtProgressionPrefix X Y q a =
      ∑ m ∈ Finset.Ioc X Y, (ArithmeticFunction.vonMangoldt m : ℂ) *
        (if m ≡ a [MOD q] then 1 else 0) := by
    unfold vonMangoldtProgressionPrefix
    simp only [mul_ite, mul_one, mul_zero]
  rw [he, mangoldt_dyadic_identity]
  apply Finset.sum_congr rfl
  intro b hb
  rw [dyadicFactorBlock_eq_separated_congruence _ _ 1 (by omega) σ,
    dyadicFactorBlock_eq_separated_congruence _ _ 2 (by omega) σ,
    dyadicFactorBlock_eq_separated_congruence _ _ 3 (by omega) σ,
    dyadicFactorBlock_eq_separated_congruence _ _ 4 (by omega) σ]

def hbSeparatedRow (s : Finset ℕ) (b j : ℕ) (σ : ℝ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ) (q a u : ℕ) : ℂ :=
  ∑ v ∈ Finset.Icc 1 (s.sup id), if u * v ∈ dyadicSlice s b ∧ u * v ≡ a [MOD q] then
    (hbBoxRight (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) v : ℂ) else 0

/-- Each left convolution is outside its row sum; each right convolution
depends on the right variable alone. The product boundary is retained exactly. -/
theorem hbSeparatedCongruenceBlock_eq_rows (s : Finset ℕ) (hpos : ∀ m ∈ s, 0 < m)
    (b j : ℕ) (σ : ℝ) (q a : ℕ) :
    hbSeparatedCongruenceBlock s b j σ q a =
      ∑ box ∈ activeFactorBoxes s b j,
        ∑ u ∈ Finset.Icc 1 (s.sup id),
          (hbBoxLeft (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) u : ℂ) *
            hbSeparatedRow s b j σ box q a u := by
  classical
  unfold hbSeparatedCongruenceBlock
  apply Finset.sum_congr rfl
  intro box hbox
  rw [productPairDomain_eq_rectangle (s := dyadicSlice s b) (B := s.sup id)
    (fun m hm ↦ hpos m (Finset.mem_filter.mp hm).1)
    (fun m hm ↦ Finset.le_sup (f := id) (Finset.mem_filter.mp hm).1), Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u hu
  rw [hbSeparatedRow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hmem : u * v ∈ dyadicSlice s b <;> by_cases hmod : u * v ≡ a [MOD q] <;>
    simp only [hmem, hmod, and_self, false_and, and_false, ite_true, ite_false, mul_zero]

theorem hbSeparatedRow_fixed_root {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q : ℕ) (hc : rootCRTCompatible A U j d f q)
    (s : Finset ℕ) (b l : ℕ) (σ : ℝ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) l).length → ℕ) (u : ℕ) :
    hbSeparatedRow s b l σ box (SinglePrimeMoment.primeModulus A U i (addSiftingDivisor d j q) f)
        (A.primeForm i (rootCRTResidue A U j d f q)) u =
      ∑ v ∈ AffineDivisorMean.dispersionProgression 0 (s.sup id) (A.primeSlopes j * u) q (templateRootDifference A i j),
        if u * v ∈ dyadicSlice s b ∧ u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
          [MOD SinglePrimeMoment.primeModulus A U i (addSiftingDivisor d j q) f] then
            (hbBoxRight (dyadicHBCutoff b) l box (hbBoxOuterSelection σ b l box) v : ℂ) else 0 := by
  classical
  have hbox : Finset.Ioc 0 (0 + s.sup id) = Finset.Icc 1 (s.sup id) := by
    ext v
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  unfold hbSeparatedRow AffineDivisorMean.dispersionProgression
  rw [hbox, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hp : u * v ∈ dyadicSlice s b ∧ u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
      [MOD SinglePrimeMoment.primeModulus A U i (addSiftingDivisor d j q) f]
  · simp only [hp, root_product_congruence_fixed A U i j d f q u v hc hp.2, ite_true]
  · simp only [hp, ite_false, ite_self]

theorem divisorRootPrimePrefix_eq_separated_HB {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (L q : ℕ) (d f : Fin k → ℕ) (t : ℕ) (σ : ℝ) :
    divisorRootPrimePrefix A U i j L q d f t =
      if rootCRTCompatible A U j d f q then
        ∑ b ∈ dyadicSlices (Finset.Ioc (A.primeForm i L) t),
          let s := Finset.Ioc (A.primeForm i L) t
          let Q := SinglePrimeMoment.primeModulus A U i (addSiftingDivisor d j q) f
          let a := A.primeForm i (rootCRTResidue A U j d f q)
          4 * hbSeparatedCongruenceBlock s b 1 σ Q a -
            6 * hbSeparatedCongruenceBlock s b 2 σ Q a +
            4 * hbSeparatedCongruenceBlock s b 3 σ Q a -
            hbSeparatedCongruenceBlock s b 4 σ Q a
      else 0 := by
  classical
  unfold divisorRootPrimePrefix
  split_ifs
  · exact vonMangoldtProgressionPrefix_eq_separated_HB _ _ _ _ σ
  · rfl

end

end Erdos287.PairPrimeMoment
