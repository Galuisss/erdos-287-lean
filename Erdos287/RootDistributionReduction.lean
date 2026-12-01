import Erdos287.PairPrimeMoment.Final
import Erdos287.TailReduction
import Erdos287.ScaleTransfer

namespace Erdos287

noncomputable section

attribute [local irreducible] sieveDimension M26

/-- The concrete signed distribution budget on the actual fixed sieve window. -/
def PairRootDistribution : Prop :=
  ∀ (A : IntegerTemplate sieveDimension), A.modulus ≤ 2 ^ (sieveDimension ^ 10) →
    ∀ (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N), ∀ (i j : Fin sieveDimension) (hij : i ≠ j),
      |PairPrimeMoment.distributionRemainder A (SieveModelIntegral.twoMarkedEquiv i j hij) N hN
        (sieveWindowLower N) (sieveWindowUpper N)| ≤ momentRelativeError * actualSievePairReference A N

theorem actualSieve_pair_bound_of_pairRootDistribution (h : PairRootDistribution)
    (A : IntegerTemplate sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i j : Fin sieveDimension) (hij : i ≠ j) :
    A.pairPrimeMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i j ≤
      pairMomentCoefficient * actualSievePairReference A N :=
  PairPrimeMoment.actualSieve_pair_bound_of_distribution A hD hN i j hij (h A hD N hN i j hij)

theorem actualSieve_eight_hits_of_pairRootDistribution (h : PairRootDistribution)
    (A : IntegerTemplate sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (group : Fin sieveDimension → Fin 26)
    (L : ℕ) (hdim : 26 * L = sieveDimension)
    (hcard : ∀ g, (IntegerTemplate.groupFiber group g).card = L) :
    ∃ r ∈ actualSieveSet A N, 8 ≤ (hitGroups (A.primeGroupCount group r)).card :=
  actualSieve_eight_hits_of_pair_bounds A hD hN group L hdim hcard
    (fun _ i _ j _ hij ↦ actualSieve_pair_bound_of_pairRootDistribution h A hD hN i j hij)

namespace RootDistributionReduction

def castTemplate {k l : ℕ} (h : k = l) (A : IntegerTemplate k) : IntegerTemplate l := h ▸ A

def castGroup {k l : ℕ} (h : k = l) (g : Fin k → Fin 26) : Fin l → Fin 26 := h ▸ g

theorem castTemplate_modulus {k l : ℕ} (h : k = l) (A : IntegerTemplate k) :
    (castTemplate h A).modulus = A.modulus := by cases h; rfl

theorem castTemplate_primeGroupCount {k l : ℕ} (h : k = l) (A : IntegerTemplate k) (g : Fin k → Fin 26) :
    (castTemplate h A).primeGroupCount (castGroup h g) = A.primeGroupCount g := by cases h; rfl

theorem castGroup_fiber_card {k l : ℕ} (h : k = l) (g : Fin k → Fin 26) (a : Fin 26) :
    (IntegerTemplate.groupFiber (castGroup h g) a).card = (IntegerTemplate.groupFiber g a).card := by cases h; rfl

theorem selected_template_gap_of_pairRootDistribution (h : PairRootDistribution) {r L : ℕ}
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (G : GroupedTemplateConstruction L) (hdim : 26 * L = sieveDimension)
    (hM : M26 ≤ s ⟨r - 1, by omega⟩) : 3 ≤ max_gap r s := by
  let M := s ⟨r - 1, by omega⟩
  let A := castTemplate hdim G.template
  let group := castGroup hdim (consecutiveGroups L)
  let N := G.sieveParameter M
  have hL : 0 < L := by have := sieveDimension_pos; omega
  have hmodulus : A.modulus = G.template.modulus := castTemplate_modulus hdim G.template
  have hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10) := by
    rw [hmodulus, ← hdim]
    exact G.modulus_le_dyadic (by rw [hdim]; exact sieveDimension_ge_million)
  have hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N := by
    apply quarter_threshold_le_scale (by exact_mod_cast hM)
      (by exact_mod_cast G.template.modulus_pos)
      (by rw [← hmodulus]; exact_mod_cast hD)
      (by exact_mod_cast groupTemplateDistanceScale_pos hL)
  have hcard : ∀ g, (IntegerTemplate.groupFiber group g).card = L := by
    intro g
    rw [castGroup_fiber_card]
    exact groupFiber_consecutiveGroups_card L g
  have hcounts : A.primeGroupCount group = G.template.primeGroupCount (consecutiveGroups L) :=
    castTemplate_primeGroupCount hdim G.template (consecutiveGroups L)
  have hpair : ∀ g, ∀ i ∈ IntegerTemplate.groupFiber group g,
      ∀ j ∈ IntegerTemplate.groupFiber group g, i ≠ j →
        A.pairPrimeMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i j ≤
          pairMomentCoefficient * actualSievePairReference A N :=
    fun _ i _ j _ hij ↦ actualSieve_pair_bound_of_pairRootDistribution h A hD hN i j hij
  have hsubset : actualSieveSet A N ⊆ G.sieveInterval M := actualSieveSet_subset A (pos_of_M26_quarter_le hN)
  have hpositive : 0 < groupFirstMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN))
      (G.template.primeGroupCount (consecutiveGroups L)) := by
    rw [← hcounts]
    exact actualSieve_groupFirst_pos A hD hN group
  have hratio := actualSieve_groupRatio_of_pair_bounds A hD hN group L hdim hcard hpair
  rw [hcounts] at hratio
  exact three_le_max_gap_of_concrete_prime_moments hr s hs hfirst hsum G hdim hM
    (actualSieveSet A N) hsubset (actualSieveWeight A N (one_lt_of_M26_quarter_le hN))
    (fun n _ ↦ actualSieveWeight_nonneg A N _ n) hpositive hratio

end RootDistributionReduction

/-- The concrete pair-root distribution budget implies the original tail statement. -/
theorem tailStatement_of_pairRootDistribution (h : PairRootDistribution) : TailStatement := by
  intro r hr s hs hfirst hsum hM
  let L := 2 ^ 16000000
  have hL : 0 < L := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hdim : 26 * L = sieveDimension := by delta sieveDimension; rfl
  obtain ⟨G⟩ := exists_groupedTemplateConstruction hL
  exact RootDistributionReduction.selected_template_gap_of_pairRootDistribution h hr s hs hfirst hsum G hdim hM

end

end Erdos287
