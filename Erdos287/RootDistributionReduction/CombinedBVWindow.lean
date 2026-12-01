import Erdos287.RootDistributionReduction.CombinedBVFamily
import Erdos287.RootDistributionReduction.CanonicalPsiWindow
import Erdos287.RootDistributionReduction.TypeIISmoothGeometry

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset FactorableUpper

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def combinedBVRootWindow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q aux L R : ℕ) : ℝ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    let hq : 0 < q := by simpa only [mul_one] using h.2.2.2.1
    letI : NeZero q := ⟨hq.ne'⟩
    let hmain : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) := by
      simpa only [mul_one] using h.2.2.2.2.1
    canonicalRootClassPsiWindow A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux q h.2.1 hmain L R
  else 0

theorem combinedBVRootWindow_eq_sub {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q aux L R : ℕ) (hLR : L ≤ R) :
    combinedBVRootWindow A e N hN q aux L R =
      combinedBVRootClassError A e N hN q aux R - combinedBVRootClassError A e N hN q aux L := by
  classical
  unfold combinedBVRootWindow combinedBVRootClassError
  split_ifs with h
  · have hq : 0 < q := by simpa only [mul_one] using h.2.2.2.1
    letI : NeZero q := ⟨hq.ne'⟩
    exact canonicalRootClassPsiWindow_eq_sub _ _ _ _ _ _ _ _ L R hLR
  · exact (sub_zero 0).symm

/-- The literal finite Ioc prime-variable window, with the actual complete
Rosser/Selberg×ρ coefficient and every signed λ polynomial-root coefficient. -/
def actualCombinedBVWindowError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) : ℂ :=
  ∑ p ∈ combinedBVPairCarrier A e N hN, actualRhoTwoStageCoefficient A e N hN L R p.1 *
    (combinedBVRootWindow A e N hN p.1 p.2 (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R) : ℂ)

theorem actualCombinedBVWindowError_eq_sub {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) :
    actualCombinedBVWindowError A e N hN L R =
      actualCombinedBVSignedRootError A e N hN L R (A.primeForm (e (.inl 0)) R) -
        actualCombinedBVSignedRootError A e N hN L R (A.primeForm (e (.inl 0)) L) := by
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  unfold actualCombinedBVWindowError actualCombinedBVSignedRootError
  simp only [combinedBVRootWindow_eq_sub A e N hN _ _ _ _ hform, Complex.ofReal_sub, mul_sub, sum_sub_distrib]

theorem actualCombinedBVWindowError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N) [NeZero (codeModulus N)] :
    ‖actualCombinedBVWindowError A e N hN L R‖ ≤ N ^ (1 - WeightedBV.bvMargin / 32) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hLN : (L : ℝ) ≤ 10 * N := (show (L : ℝ) ≤ R by exact_mod_cast hLR).trans hRN
  have hNR : N ≤ (R : ℝ) := hNL.trans (by exact_mod_cast hLR)
  have hpoint (t : ℕ) (htN : (t : ℝ) ≤ 10 * N) (hNt : N ≤ t) :
      ‖actualCombinedBVSignedRootError A e N hN L R (A.primeForm (e (.inl 0)) t)‖ ≤
        N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - WeightedBV.bvMargin / 16)) := by
    have hform : N ≤ (A.primeForm (e (.inl 0)) t : ℝ) :=
      hNt.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) t).le)
    have hh := (actualCombinedBVSignedRootError_M26 A e hD hN L R hform).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (primeForm_endpoint_bounds_M26 A hD hN _ htN)
        (by norm_num [WeightedBV.bvMargin] : 0 ≤ 1 - WeightedBV.bvMargin / 16))
    rwa [← Real.rpow_mul hN0.le] at hh
  have hAi1 : (1 : ℝ) ≤ A.primeSlopes (e (.inl 0)) := by exact_mod_cast A.primeSlopes_pos _
  have htwo : 2 ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (show 2 ≤ 16 * (A.primeSlopes (e (.inl 0)) : ℝ) by linarith only [hAi1]).trans
      (sixteen_slope_tiny_M26 A hD hN _)
  rw [actualCombinedBVWindowError_eq_sub A e N hN L R hLR]
  calc
    _ ≤ ‖actualCombinedBVSignedRootError A e N hN L R (A.primeForm (e (.inl 0)) R)‖ +
        ‖actualCombinedBVSignedRootError A e N hN L R (A.primeForm (e (.inl 0)) L)‖ := norm_sub_le _ _
    _ ≤ 2 * N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - WeightedBV.bvMargin / 16)) := by
      linarith only [hpoint R hRN hNR, hpoint L hLN hNL]
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - WeightedBV.bvMargin / 16)) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = N ^ (1 / (10 : ℝ) ^ 18 + (1 + 1 / (10 : ℝ) ^ 18) * (1 - WeightedBV.bvMargin / 16)) :=
      (Real.rpow_add hN0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [WeightedBV.bvMargin])

end

end Erdos287.PairPrimeMoment
