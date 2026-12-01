import Erdos287.ClassicalDI.Dispersion.UnitHB

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem dyadicSlice_Ioc_eq_window (X Y block : ℕ) :
    dyadicSlice (Ioc X Y) block = Ioc (hbWindowLower X block) (hbWindowUpper Y block) := by
  ext m
  simpa only [mem_Ioc] using mem_hbWindow_iff X Y block m

theorem weighted_rootUnitMangoldtWindow_HB_block {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (σ₀ : ℝ) (X Y block : ℕ) :
    (∑ a ∈ S, C a * (rootUnitMangoldtWindow q (c a) (hbWindowLower X block) (hbWindowUpper Y block) : ℂ)) =
      4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1,
        hbUnitCenteredRootBox S C q c σ₀ block 1 box X Y) -
      6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2,
        hbUnitCenteredRootBox S C q c σ₀ block 2 box X Y) +
      4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3,
        hbUnitCenteredRootBox S C q c σ₀ block 3 box X Y) -
          (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4,
        hbUnitCenteredRootBox S C q c σ₀ block 4 box X Y) := by
  classical
  let F : ℕ → ι → ℂ := fun j a =>
    ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
    ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
      (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) p.1 : ℂ) *
      (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) p.2 : ℂ) *
      (typeIResidueTest q (c a) p.2 (p.1 : ℤ) : ℂ)
  have hroot (a : ι) :
      (rootUnitMangoldtWindow q (c a) (hbWindowLower X block) (hbWindowUpper Y block) : ℂ) =
        4 * F 1 a - 6 * F 2 a + 4 * F 3 a - F 4 a := by
    rw [rootUnitMangoldtWindow, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
    rw [← dyadicSlice_Ioc_eq_window, mangoldt_dyadic_block_identity (Ioc X Y)]
    have hj (j : ℕ) (hj : 1 ≤ j) := dyadicFactorBlock_eq_active_separated_boxes (Ioc X Y)
      (fun m => (typeIResidueTest q (c a) 1 (m : ℤ) : ℂ)) block j hj σ₀
    rw [hj 1 (by omega), hj 2 (by omega), hj 3 (by omega), hj 4 (by omega)]
    simp_rw [typeIResidueTest_product]
    rfl
  simp_rw [hroot]
  have hlin := finite_HB_four_exchange S {block} C
    (fun a _ => F 1 a) (fun a _ => F 2 a) (fun a _ => F 3 a) (fun a _ => F 4 a)
  simp only [sum_singleton] at hlin
  rw [hlin]
  have hj (j : ℕ) : (∑ a ∈ S, C a * F j a) =
      ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
        hbUnitCenteredRootBox S C q c σ₀ block j box X Y :=
    sum_weighted_sum_exchange S (activeFactorBoxes (Ioc X Y) block j) C _
  rw [hj 1, hj 2, hj 3, hj 4]

theorem actualCanonicalUnitRootWindow_HB_block {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (q aux : ℕ) (σ₀ : ℝ) (X Y block : ℕ) :
    squarefreeArithmeticFactor f q * (actualCanonicalUnitRootWindow A e N hN q aux
      (hbWindowLower X block) (hbWindowUpper Y block) : ℂ) =
      4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1,
        actualUnitRootHBBox A e N hN f q aux σ₀ block 1 box X Y) -
      6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2,
        actualUnitRootHBBox A e N hN f q aux σ₀ block 2 box X Y) +
      4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3,
        actualUnitRootHBBox A e N hN f q aux σ₀ block 3 box X Y) -
          (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4,
        actualUnitRootHBBox A e N hN f q aux σ₀ block 4 box X Y) := by
  classical
  by_cases h : poissonLabelGood A e N 1 aux q
  · letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    unfold actualCanonicalUnitRootWindow actualUnitRootHBBox
    simp only [dite_eq_left h]
    let Q := A.primeSlopes (e (.inl 0)) * (modulus A * aux * q)
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero)
      (by simpa only [mul_one] using h.2.2.2.1)).ne'⟩
    have he := weighted_rootUnitMangoldtWindow_HB_block (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux q h.2.1)
      Q (fun a => canonicalPrimeResidue A preCutoff e aux q a h.2.1
        (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1)) σ₀ X Y block
    rw [← he]
    simp only [canonicalUnitRootWindow, Complex.ofReal_sum, Complex.ofReal_mul, retainedRootWFWeight, mul_sum]
    apply sum_congr rfl
    intro a ha
    simp only [Q, SieveModel.modulus, mul_one, mul_assoc]
    ring
  · simp only [actualCanonicalUnitRootWindow, actualUnitRootHBBox, dite_eq_right h,
      Complex.ofReal_zero, mul_zero, sum_const_zero, sub_self, zero_add]

end
end Erdos287.ClassicalDI.Dispersion
