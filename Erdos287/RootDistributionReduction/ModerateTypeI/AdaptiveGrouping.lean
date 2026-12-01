import Erdos287.RootDistributionReduction.ModerateTypeI.Family

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem sum_dyadicSlice_eq {K : Type*} [AddCommMonoid K] (S : Finset ℕ) (F : ℕ → K) :
    (∑ x ∈ S, F x) = ∑ b ∈ dyadicSlices S, ∑ x ∈ dyadicSlice S b, F x := by
  classical
  have hmap : ∀ x ∈ S, FactorableUpper.dyadicIndex x ∈ dyadicSlices S :=
    fun x hx ↦ mem_image.mpr ⟨x, hx, rfl⟩
  exact (sum_fiberwise_of_maps_to hmap F).symm

theorem hbUnitCenteredRootBox_order_eq_factorBlock {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (X Y : ℕ) :
    (∑ box ∈ activeFactorBoxes (Ioc X Y) block j, hbUnitCenteredRootBox S C q c σ block j box X Y) =
      ∑ a ∈ S, C a * dyadicFactorBlock (Ioc X Y)
        (fun m ↦ (typeIResidueTest q (c a) 1 (m : ℤ) : ℂ)) block j := by
  classical
  unfold hbUnitCenteredRootBox
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum, dyadicFactorBlock_eq_active_separated_boxes _ _ block j hj σ]
  congr 1
  apply sum_congr rfl
  intro box hbox
  apply sum_congr rfl
  intro p hp
  rw [typeIResidueTest_product]

theorem hbUnitCenteredRootBox_order_sigma_invariant {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (σ τ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (X Y : ℕ) :
    (∑ box ∈ activeFactorBoxes (Ioc X Y) block j, hbUnitCenteredRootBox S C q c σ block j box X Y) =
      ∑ box ∈ activeFactorBoxes (Ioc X Y) block j, hbUnitCenteredRootBox S C q c τ block j box X Y := by
  rw [hbUnitCenteredRootBox_order_eq_factorBlock _ _ _ _ σ block j hj,
    hbUnitCenteredRootBox_order_eq_factorBlock _ _ _ _ τ block j hj]

attribute [local irreducible] sieveDimension M26

theorem actualUnitRootHBBox_order_sigma_invariant {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (q aux : ℕ) (σ τ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (X Y : ℕ) :
    (∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
      actualUnitRootHBBox A e N hN f q aux σ block j box X Y) =
      ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
        actualUnitRootHBBox A e N hN f q aux τ block j box X Y := by
  classical
  unfold actualUnitRootHBBox
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · simp only [dite_eq_left h]
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact hbUnitCenteredRootBox_order_sigma_invariant _ _ _ _ σ τ block j hj X Y
  · simp only [dite_eq_right h, sum_const_zero]

/-- Each prime dyadic block may use its own genuine HB grouping parameter. -/
theorem actualCanonicalUnitRootWindow_HB_blockwise {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (q aux : ℕ) (σ : ℕ → ℝ) (X Y : ℕ) :
    squarefreeArithmeticFactor f q * (actualCanonicalUnitRootWindow A e N hN q aux X Y : ℂ) =
      ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1,
          actualUnitRootHBBox A e N hN f q aux (σ block) block 1 box X Y) -
        6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2,
          actualUnitRootHBBox A e N hN f q aux (σ block) block 2 box X Y) +
        4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3,
          actualUnitRootHBBox A e N hN f q aux (σ block) block 3 box X Y) -
        (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4,
          actualUnitRootHBBox A e N hN f q aux (σ block) block 4 box X Y)) := by
  rw [actualCanonicalUnitRootWindow_HB A e N hN f q aux 0 X Y]
  apply sum_congr rfl
  intro block hb
  rw [actualUnitRootHBBox_order_sigma_invariant A e N hN f q aux 0 (σ block) block 1 (by omega),
    actualUnitRootHBBox_order_sigma_invariant A e N hN f q aux 0 (σ block) block 2 (by omega),
    actualUnitRootHBBox_order_sigma_invariant A e N hN f q aux 0 (σ block) block 3 (by omega),
    actualUnitRootHBBox_order_sigma_invariant A e N hN f q aux 0 (σ block) block 4 (by omega)]

end

end Erdos287.PairPrimeMoment
