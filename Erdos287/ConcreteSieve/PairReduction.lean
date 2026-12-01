import Erdos287.ConcreteSieve.GroupFirst

/-! The remaining actual pair-prime upper bound implies the numerical group-moment ratio. -/

namespace Erdos287

noncomputable section

open KernelIntegrals

attribute [local irreducible] sieveDimension M26

def actualSievePairReference (A : IntegerTemplate sieveDimension) (N : ℝ) : ℝ :=
  ((sieveWindowUpper N : ℝ) - sieveWindowLower N) * sieveSmoothL /
    ZeroMomentMellin.zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N

theorem actualSieve_pair_reference (A : IntegerTemplate sieveDimension) (N : ℝ) :
    actualSievePairReference A N = (sieveSmoothL / sieveSmoothI) * actualSieveZeroReference A N := by
  unfold actualSievePairReference actualSieveZeroReference ZeroMomentMellin.zeroMomentReference
  field_simp [sieveSmoothI_pos.ne']

theorem actualSievePairReference_nonneg (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 0 ≤ actualSievePairReference A N := by
  rw [actualSieve_pair_reference]
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hL0 : 0 ≤ sieveSmoothL :=
    (by positivity : (0 : ℝ) ≤ 1 / (sieveDimension : ℝ) ^ (4 * sieveDimension)).trans
      sieveSmoothL_lower_bound
  exact mul_nonneg (div_nonneg hL0 sieveSmoothI_pos.le) (actualSieveZeroReference_pos A hN).le

theorem actualSieve_groupSecond_of_pair_bounds (A : IntegerTemplate sieveDimension)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (group : Fin sieveDimension → Fin 26)
    (L : ℕ) (hdim : 26 * L = sieveDimension)
    (hcard : ∀ g, (IntegerTemplate.groupFiber group g).card = L)
    (hpair : ∀ g, ∀ i ∈ IntegerTemplate.groupFiber group g,
      ∀ j ∈ IntegerTemplate.groupFiber group g, i ≠ j →
        A.pairPrimeMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i j ≤
          pairMomentCoefficient * actualSievePairReference A N) :
    groupSecondMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN))
        (A.primeGroupCount group) ≤
      groupFirstMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN))
        (A.primeGroupCount group) +
        pairMomentCoefficient * (1 + kernelRelativeError) * sieveKernelT ^ 2 *
          actualSieveZeroReference A N / 26 := by
  have hC : 0 ≤ pairMomentCoefficient := by
    norm_num [pairMomentCoefficient, momentRelativeError]
  have hU := mul_nonneg hC (actualSievePairReference_nonneg A hN)
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hdimR : 26 * (L : ℝ) = sieveDimension := by exact_mod_cast hdim
  have hsub : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
  have hcount : (26 : ℝ) * L * ((L - 1 : ℕ) : ℝ) ≤ (sieveDimension : ℝ) ^ 2 / 26 := by
    nlinarith [mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 26 * L)]
  have hkernel : (sieveDimension : ℝ) ^ 2 * (sieveSmoothL / sieveSmoothI) ≤
      (1 + kernelRelativeError) * sieveKernelT ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left sieveSmooth_L_ratio (sq_nonneg (sieveDimension : ℝ))
    convert hm using 1 <;> field_simp <;> ring
  have href := mul_le_mul_of_nonneg_right hkernel
    (mul_nonneg hC (actualSieveZeroReference_pos A hN).le)
  have hbound : 26 * (L : ℝ) * ((L - 1 : ℕ) : ℝ) *
      (pairMomentCoefficient * actualSievePairReference A N) ≤
      pairMomentCoefficient * (1 + kernelRelativeError) * sieveKernelT ^ 2 *
        actualSieveZeroReference A N / 26 := by
    calc
      _ ≤ ((sieveDimension : ℝ) ^ 2 / 26) *
          (pairMomentCoefficient * actualSievePairReference A N) :=
        mul_le_mul_of_nonneg_right hcount hU
      _ ≤ _ := by
        rw [actualSieve_pair_reference]
        nlinarith only [href]
  exact (A.groupSecondMoment_le_of_pair_bounds group _ _ L _ hcard hpair).trans
    (add_le_add le_rfl hbound)

theorem actualSieve_groupRatio_of_pair_bounds (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (group : Fin sieveDimension → Fin 26)
    (L : ℕ) (hdim : 26 * L = sieveDimension)
    (hcard : ∀ g, (IntegerTemplate.groupFiber group g).card = L)
    (hpair : ∀ g, ∀ i ∈ IntegerTemplate.groupFiber group g,
      ∀ j ∈ IntegerTemplate.groupFiber group g, i ≠ j →
        A.pairPrimeMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i j ≤
          pairMomentCoefficient * actualSievePairReference A N) :
    26 * (∑ n ∈ actualSieveSet A N, actualSieveWeight A N (one_lt_of_M26_quarter_le hN) n) *
        groupSecondMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN))
          (A.primeGroupCount group) /
      groupFirstMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN))
        (A.primeGroupCount group) ^ 2 ≤ groupMomentRatioBound := by
  apply groupMomentRatio_le_of_raw_moments _ _ _ (actualSieveZeroReference A N) sieveKernelT
    (actualSieveZeroReference_pos A hN) sieveKernelT_gt.le
    (Finset.sum_nonneg (fun n _ => actualSieveWeight_nonneg _ _ _ n))
  · simpa only [momentRelativeError] using (actualSieve_mass_bounds A hD hN).2
  · exact actualSieve_groupFirst_lower A hD hN group
  · exact actualSieve_groupSecond_of_pair_bounds A hN group L hdim hcard hpair

theorem actualSieve_eight_hits_of_pair_bounds (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (group : Fin sieveDimension → Fin 26)
    (L : ℕ) (hdim : 26 * L = sieveDimension)
    (hcard : ∀ g, (IntegerTemplate.groupFiber group g).card = L)
    (hpair : ∀ g, ∀ i ∈ IntegerTemplate.groupFiber group g,
      ∀ j ∈ IntegerTemplate.groupFiber group g, i ≠ j →
        A.pairPrimeMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i j ≤
          pairMomentCoefficient * actualSievePairReference A N) :
    ∃ n ∈ actualSieveSet A N, 8 ≤ (hitGroups (A.primeGroupCount group n)).card := by
  exact exists_eight_hit_groups_of_ratio _ _ _
    (fun n _ => actualSieveWeight_nonneg _ _ _ n)
    (fun n _ g => A.primeGroupCount_nonneg group n g)
    (actualSieve_groupFirst_pos A hD hN group)
    (actualSieve_groupRatio_of_pair_bounds A hD hN group L hdim hcard hpair)

end

end Erdos287
