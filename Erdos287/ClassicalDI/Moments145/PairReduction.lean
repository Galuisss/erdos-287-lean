import Erdos287.ClassicalDI.Moments145.Concrete

namespace Erdos287.ClassicalDI.Moments145

noncomputable section

attribute [local irreducible] sieveDimension M0

abbrev pairReference (A : IntegerTemplate sieveDimension) (N : ℝ) : ℝ := SieveModel.pairReference A N

theorem actualSieve_pair_reference (A : IntegerTemplate sieveDimension) (N : ℝ) :
    pairReference A N = (smoothL / smoothI) * zeroReference A N := by
  unfold pairReference SieveModel.pairReference SieveModel.reference zeroReference
  field_simp [smoothI_pos.ne']

theorem pairReference_nonneg (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : 1000 ≤ N) : 0 ≤ pairReference A N := by
  rw [actualSieve_pair_reference]
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hL0 : 0 ≤ smoothL :=
    (by positivity : (0 : ℝ) ≤ 1 / (sieveDimension : ℝ) ^ (4 * sieveDimension)).trans
      smoothL_lower_bound
  exact mul_nonneg (div_nonneg hL0 smoothI_pos.le) (zeroReference_pos A hN).le

theorem actualSieve_groupSecond_of_pair_bounds (A : IntegerTemplate sieveDimension)
    {N : ℝ} (hN : 1000 ≤ N) (group : Fin sieveDimension → Fin 145)
    (L : ℕ) (hdim : 145 * L = sieveDimension)
    (hcard : ∀ g, (groupFiber group g).card = L)
    (hpair : ∀ g, ∀ i ∈ groupFiber group g,
      ∀ j ∈ groupFiber group g, i ≠ j →
        A.pairPrimeMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN)) i j ≤
          pairMomentCoefficient * pairReference A N) :
    groupSecondMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN))
        (primeGroupCount A group) ≤
      groupFirstMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN))
        (primeGroupCount A group) +
        pairMomentCoefficient * (1 + kernelRelativeError) * kernelT ^ 2 *
          zeroReference A N / 145 := by
  have hC : 0 ≤ pairMomentCoefficient := by
    norm_num [pairMomentCoefficient, momentRelativeError, momentError, bs]
  have hU := mul_nonneg hC (pairReference_nonneg A hN)
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hdimR : 145 * (L : ℝ) = sieveDimension := by exact_mod_cast hdim
  have hsub : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
  have hcount : (145 : ℝ) * L * ((L - 1 : ℕ) : ℝ) ≤ (sieveDimension : ℝ) ^ 2 / 145 := by
    nlinarith [mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 145 * L)]
  have hkernel : (sieveDimension : ℝ) ^ 2 * (smoothL / smoothI) ≤
      (1 + kernelRelativeError) * kernelT ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left sieveSmooth_L_ratio (sq_nonneg (sieveDimension : ℝ))
    convert hm using 1 <;> field_simp <;> ring
  have href := mul_le_mul_of_nonneg_right hkernel
    (mul_nonneg hC (zeroReference_pos A hN).le)
  have hbound : 145 * (L : ℝ) * ((L - 1 : ℕ) : ℝ) *
      (pairMomentCoefficient * pairReference A N) ≤
      pairMomentCoefficient * (1 + kernelRelativeError) * kernelT ^ 2 *
        zeroReference A N / 145 := by
    calc
      _ ≤ ((sieveDimension : ℝ) ^ 2 / 145) *
          (pairMomentCoefficient * pairReference A N) :=
        mul_le_mul_of_nonneg_right hcount hU
      _ ≤ _ := by
        rw [actualSieve_pair_reference]
        nlinarith only [href]
  exact (groupSecondMoment_le_of_pair_bounds A group _ _ L _ hcard hpair).trans
    (add_le_add le_rfl hbound)

theorem actualSieve_groupRatio_of_moment_bounds (A : IntegerTemplate sieveDimension)
    {N : ℝ} (hN : 1000 ≤ N) (group : Fin sieveDimension → Fin 145)
    (L : ℕ) (hdim : 145 * L = sieveDimension)
    (hcard : ∀ g, (groupFiber group g).card = L)
    (hzero : (∑ n ∈ SieveModel.sieveSet A N, SieveModel.weight A N (one_lt_of_thousand_le hN) n) ≤
      (1 + momentError) * zeroReference A N)
    (hsingle : ∀ i, (1 - momentError) * primeReference A N ≤
      A.singlePrimeMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN)) i)
    (hpair : ∀ g, ∀ i ∈ groupFiber group g, ∀ j ∈ groupFiber group g, i ≠ j →
      A.pairPrimeMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN)) i j ≤
        pairMomentCoefficient * pairReference A N) :
    145 * (∑ n ∈ SieveModel.sieveSet A N, SieveModel.weight A N (one_lt_of_thousand_le hN) n) *
        groupSecondMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN))
          (primeGroupCount A group) /
      groupFirstMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN))
        (primeGroupCount A group) ^ 2 ≤ groupMomentRatioBound := by
  apply groupMomentRatio_le_of_raw_moments _ _ _ (zeroReference A N) kernelT
    (zeroReference_pos A hN) kernelT_gt.le
    (Finset.sum_nonneg (fun n _ => SieveModel.weight_nonneg _ _ _ n))
  · exact hzero
  · exact actualSieve_groupFirst_lower A hN group hsingle
  · exact actualSieve_groupSecond_of_pair_bounds A hN group L hdim hcard hpair

theorem actualSieve_forty_hits_of_moment_bounds (A : IntegerTemplate sieveDimension)
    {N : ℝ} (hN : 1000 ≤ N) (group : Fin sieveDimension → Fin 145)
    (L : ℕ) (hdim : 145 * L = sieveDimension)
    (hcard : ∀ g, (groupFiber group g).card = L)
    (hzero : (∑ n ∈ SieveModel.sieveSet A N, SieveModel.weight A N (one_lt_of_thousand_le hN) n) ≤
      (1 + momentError) * zeroReference A N)
    (hsingle : ∀ i, (1 - momentError) * primeReference A N ≤
      A.singlePrimeMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN)) i)
    (hpair : ∀ g, ∀ i ∈ groupFiber group g, ∀ j ∈ groupFiber group g, i ≠ j →
      A.pairPrimeMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN)) i j ≤
        pairMomentCoefficient * pairReference A N) :
    ∃ n ∈ SieveModel.sieveSet A N, 40 ≤ (hitGroups (primeGroupCount A group n)).card :=
  exists_forty_hit_groups_of_ratio _ _ _
    (fun n _ => SieveModel.weight_nonneg _ _ _ n)
    (fun n _ g => primeGroupCount_nonneg _ _ _ _)
    (actualSieve_groupFirst_pos A hN group hsingle)
    (actualSieve_groupRatio_of_moment_bounds A hN group L hdim hcard hzero hsingle hpair)

end

end Erdos287.ClassicalDI.Moments145
