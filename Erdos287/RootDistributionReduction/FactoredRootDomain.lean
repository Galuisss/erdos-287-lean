import Erdos287.RootDistributionReduction.PrefixFactorable

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

theorem root_product_congruence_factor_fixed {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q u v s : ℕ) (hs : s ∣ q) (hc : rootCRTCompatible A U j d f q)
    (hprod : u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
      [MOD primeModulus A U i (addSiftingDivisor d j q) f]) :
    ((A.primeSlopes j * u * v : ℕ) : ZMod s) = (templateRootDifference A i j : ZMod s) := by
  have hh := root_product_congruence_fixed A U i j d f q u v hc hprod
  have he := congrArg (ZMod.castHom hs (ZMod s)) hh
  simpa only [map_natCast, map_intCast] using he

theorem fixed_template_root_factor_isUnit {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q s : ℕ) (hs : s ∣ q) (hij : i ≠ j) (hdi : d i = 1) (hfi : f i = 1)
    (hc : rootCRTCompatible A U j d f q) : IsUnit (templateRootDifference A i j : ZMod s) := by
  have hh := (fixed_template_root_isUnit A U i j d f q hij hdi hfi hc).map (ZMod.castHom hs (ZMod s))
  simpa only [map_intCast] using hh

def hbProductBoxRow (S : Finset ℕ) (b j : ℕ) (σ : ℝ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ) (a : ℕ) (q root u : ℕ) : ℂ :=
  ∑ v ∈ Finset.Ico (2 ^ a) (2 ^ (a + 1)), if u * v ∈ dyadicSlice S b ∧ u * v ≡ root [MOD q] then
    (dyadicArithmeticFactor (hbBoxRight (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box)) a v : ℂ) else 0

theorem hbSeparatedCongruenceBlock_eq_product_rows (S : Finset ℕ) (b j : ℕ) (σ : ℝ) (q root : ℕ) :
    hbSeparatedCongruenceBlock S b j σ q root =
      ∑ box ∈ activeFactorBoxes S b j,
        ∑ c ∈ Finset.range (Nat.log 2 (S.sup id) + 1), ∑ a ∈ Finset.range (Nat.log 2 (S.sup id) + 1),
          ∑ u ∈ Finset.Ico (2 ^ c) (2 ^ (c + 1)),
            (dyadicArithmeticFactor (hbBoxLeft (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box)) c u : ℂ) *
              hbProductBoxRow S b j σ box a q root u := by
  classical
  rw [hbSeparatedCongruenceBlock_eq_product_boxes]
  apply Finset.sum_congr rfl
  intro box hbox
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro u hu
  rw [hbProductBoxRow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [mul_ite, mul_zero]

/-- The short factor s of the actual q=r*s modulus gives the fixed-root
Type II progression; both the original product interval and full CRT class stay. -/
theorem hbProductBoxRow_fixed_short_root {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q short : ℕ) (hshort : short ∣ q) (hc : rootCRTCompatible A U j d f q)
    (S : Finset ℕ) (b l : ℕ) (σ : ℝ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) l).length → ℕ) (a u : ℕ) :
    hbProductBoxRow S b l σ box a (primeModulus A U i (addSiftingDivisor d j q) f)
        (A.primeForm i (rootCRTResidue A U j d f q)) u =
      ∑ v ∈ AffineDivisorMean.dispersionProgression (2 ^ a - 1) (2 ^ a) (A.primeSlopes j * u) short (templateRootDifference A i j),
        if u * v ∈ dyadicSlice S b ∧ u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
          [MOD primeModulus A U i (addSiftingDivisor d j q) f] then
            (dyadicArithmeticFactor (hbBoxRight (dyadicHBCutoff b) l box (hbBoxOuterSelection σ b l box)) a v : ℂ) else 0 := by
  classical
  unfold hbProductBoxRow AffineDivisorMean.dispersionProgression
  rw [dyadic_product_box_eq_Ioc, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hp : u * v ∈ dyadicSlice S b ∧ u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
      [MOD primeModulus A U i (addSiftingDivisor d j q) f]
  · simp only [hp, root_product_congruence_factor_fixed A U i j d f q u v short hshort hc hp.2, ite_true]
  · simp only [hp, ite_false, ite_self]

/-- The actual squared row has both short-modulus congruences and both full
CRT/product-boundary coefficients, ready for Type II deletions. -/
theorem hbProductBoxRow_dispersion_square {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q short : ℕ) (hshort : short ∣ q) (hc : rootCRTCompatible A U j d f q)
    (S : Finset ℕ) (b l : ℕ) (σ : ℝ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) l).length → ℕ) (a u : ℕ) :
    let Q := primeModulus A U i (addSiftingDivisor d j q) f
    let root := A.primeForm i (rootCRTResidue A U j d f q)
    let row := hbProductBoxRow S b l σ box a Q root u
    let c := fun v ↦ if u * v ∈ dyadicSlice S b ∧ u * v ≡ root [MOD Q] then
      (dyadicArithmeticFactor (hbBoxRight (dyadicHBCutoff b) l box (hbBoxOuterSelection σ b l box)) a v : ℂ) else 0
    row * star row =
      ∑ v₁ ∈ AffineDivisorMean.dispersionProgression (2 ^ a - 1) (2 ^ a) (A.primeSlopes j * u) short (templateRootDifference A i j),
        ∑ v₂ ∈ AffineDivisorMean.dispersionProgression (2 ^ a - 1) (2 ^ a) (A.primeSlopes j * u) short (templateRootDifference A i j),
          c v₁ * star (c v₂) := by
  classical
  dsimp only
  rw [hbProductBoxRow_fixed_short_root A U i j d f q short hshort hc S b l σ box a u,
    star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mul_sum]

theorem scaled_outer_box_sum {K : Type*} [AddCommMonoid K] (a b : ℕ) (ha : 0 < a) (f : ℕ → K) :
    (∑ u ∈ Finset.Ico (2 ^ b) (2 ^ (b + 1)), f u) =
      ∑ U ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).image (fun u ↦ a * u), f (U / a) := by
  classical
  rw [Finset.sum_image (fun u hu v hv h ↦ Nat.eq_of_mul_eq_mul_left ha h)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Nat.mul_div_cancel_left u ha]

end

end Erdos287.PairPrimeMoment
