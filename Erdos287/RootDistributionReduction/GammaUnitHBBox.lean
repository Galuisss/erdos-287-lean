import Erdos287.RootDistributionReduction.GammaLargeCoefficient
import Erdos287.RootDistributionReduction.TypeIUnitBox

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def actualUnitRootHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (q aux : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    hbUnitCenteredRootBox (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux q h.2.1)
      Q (fun a ↦ canonicalPrimeResidue A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1)
      σ block j box X Y
  else 0

theorem actualUnitRootHBBox_eq_row {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (q aux : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (hzero : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) 1 = 0) :
    actualUnitRootHBBox A e N hN f q aux σ block j box X Y =
      actualTypeILabelRow A e N hN f 1 aux q (Icc 1 Y)
        (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          σ block j box 1 Y (hbWindowLower X block) (hbWindowUpper Y block) := by
  classical
  unfold actualUnitRootHBBox actualTypeILabelRow
  split_ifs with h
  · letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact hbUnitCenteredRootBox_eq_row _ _ _ _ _ _ _ _ X Y hzero
  · rfl

def actualUnitHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ :=
  ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
    ∑ q ∈ typeIWFCarrier N, actualUnitRootHBBox A e N hN f q aux σ block j box X Y

theorem actualUnitHBBox_eq_row {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (hzero : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) 1 = 0) :
    actualUnitHBBox A e N hN f σ block j box X Y =
      actualTypeIRow A e N hN f (typeIWFCarrier N) (Icc 1 Y)
        (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          σ block j box 1 Y (hbWindowLower X block) (hbWindowUpper Y block) := by
  unfold actualUnitHBBox actualTypeIRow
  apply sum_congr rfl
  intro aux haux
  exact sum_congr rfl (fun q hq ↦ actualUnitRootHBBox_eq_row A e N hN f q aux σ block j box X Y hzero)

theorem actualGammaUnitHBBox_veryLong_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {σ : ℝ} {block j : ℕ}
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R t : ℕ)
    (hRN : (R : ℝ) ≤ 10 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R))
    (hI : hbBoxTypeI σ block j box) (hVeryLong : hbBoxVeryLong N σ block j box) :
    ‖actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ block j box
      (A.primeForm (e (.inl 0)) L) t‖ ≤ N ^ (97 / 100 : ℝ) := by
  rw [actualUnitHBBox_eq_row A e N hN _ σ block j box _ t
    (hbBoxVeryLong_at_one_zero (one_lt_of_M26_quarter_le hN) box hVeryLong)]
  have hB : 0 < A.primeForm (e (.inl 0)) R :=
    lt_of_le_of_lt (Nat.zero_le R) (primeForm_gt_variable A (e (.inl 0)) R)
  have htN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast htt).trans
      (primeForm_endpoint_bounds_M26 A hD hN _ hRN)
  apply actualTypeIRow_plain_veryLong_M26 A e hD hN _ (gammaLargeCoefficient_divisor_bound A e N hN L R)
    (typeIWFCarrier N) (Icc 1 t) (fun q hq ↦ typeIWFCarrier_bounds (pos_of_M26_quarter_le hN) hq)
    (fun v hv ↦ (mem_Icc.mp hv).1) hB hRN (le_refl _) hj hj4 box hbox hI hVeryLong
      1 t (hbWindowLower (A.primeForm (e (.inl 0)) L) block) (hbWindowUpper t block) (le_refl _) htN
  exact (show (hbWindowUpper t block : ℝ) ≤ t by exact_mod_cast min_le_left t (2 ^ (block + 1) - 1)).trans htN

end

end Erdos287.PairPrimeMoment
