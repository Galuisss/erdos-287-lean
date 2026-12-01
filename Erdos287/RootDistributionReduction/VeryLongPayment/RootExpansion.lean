import Erdos287.RootDistributionReduction.GammaUnitHBBox
import Erdos287.RootDistributionReduction.UnitHBExchange

/-! The literal unit-centered root prefix has the complete four-term HB box expansion. -/

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem weighted_rootUnitMangoldtWindow_HB {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (σ : ℝ) (X Y : ℕ) :
    (∑ a ∈ S, C a * (rootUnitMangoldtWindow q (c a) X Y : ℂ)) =
      ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1, hbUnitCenteredRootBox S C q c σ block 1 box X Y) -
          6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2, hbUnitCenteredRootBox S C q c σ block 2 box X Y) +
          4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3, hbUnitCenteredRootBox S C q c σ block 3 box X Y) -
          (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4, hbUnitCenteredRootBox S C q c σ block 4 box X Y)) := by
  classical
  let F : ℕ → ι → ℕ → ℂ := fun j a block =>
    ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
      ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
          (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
            (typeIResidueTest q (c a) p.2 (p.1 : ℤ) : ℂ)
  have hroot (a : ι) : (rootUnitMangoldtWindow q (c a) X Y : ℂ) =
      ∑ block ∈ dyadicSlices (Ioc X Y), (4 * F 1 a block - 6 * F 2 a block + 4 * F 3 a block - F 4 a block) :=
    rootUnitMangoldtWindow_separated_HB q (c a) X Y σ
  simp_rw [hroot]
  rw [finite_HB_four_exchange]
  apply sum_congr rfl
  intro block hblock
  have hj (j : ℕ) : (∑ a ∈ S, C a * F j a block) =
      ∑ box ∈ activeFactorBoxes (Ioc X Y) block j, hbUnitCenteredRootBox S C q c σ block j box X Y := by
    exact sum_weighted_sum_exchange S (activeFactorBoxes (Ioc X Y) block j) C _
  rw [hj 1, hj 2, hj 3, hj 4]

attribute [local irreducible] sieveDimension M26

theorem actualCanonicalUnitRootWindow_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (q aux : ℕ) (σ : ℝ) (X Y : ℕ) :
    squarefreeArithmeticFactor f q * (actualCanonicalUnitRootWindow A e N hN q aux X Y : ℂ) =
      ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1, actualUnitRootHBBox A e N hN f q aux σ block 1 box X Y) -
          6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2, actualUnitRootHBBox A e N hN f q aux σ block 2 box X Y) +
          4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3, actualUnitRootHBBox A e N hN f q aux σ block 3 box X Y) -
          (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4, actualUnitRootHBBox A e N hN f q aux σ block 4 box X Y)) := by
  classical
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    unfold actualCanonicalUnitRootWindow actualUnitRootHBBox
    simp only [dite_eq_left h]
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have he := weighted_rootUnitMangoldtWindow_HB (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux q h.2.1)
      Q (fun a => canonicalPrimeResidue A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1) σ X Y
    rw [← he]
    simp only [canonicalUnitRootWindow, complex_finset_sum, Complex.ofReal_mul, retainedRootWFWeight, mul_sum]
    apply sum_congr rfl
    intro a ha
    simp only [Q, mul_one, mul_assoc]
    ring
  · simp only [actualCanonicalUnitRootWindow, actualUnitRootHBBox, dif_neg h,
      Complex.ofReal_zero, mul_zero, sum_const_zero, sub_self, zero_add]

end
end Erdos287.PairPrimeMoment
