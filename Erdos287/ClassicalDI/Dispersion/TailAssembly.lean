import Erdos287.ClassicalDI.Dispersion.PairBudget
import Erdos287.ClassicalDI.Template145.Concrete
import Erdos287.ClassicalDI.Moments145.PairReduction
import Erdos287.ClassicalDI.Threshold.ScaleTransfer
import Erdos287.ClassicalDI.Goal

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel

attribute [local irreducible] sieveDimension M0 blockSize groupCount

def ZeroMomentBudget : Prop :=
  ∀ (A : IntegerTemplate sieveDimension), A.modulus ≤ 2 ^ (sieveDimension ^ 10) →
    ∀ (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N),
      (∑ n ∈ sieveSet A N, weight A N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) n) ≤
        (1 + momentError) * Moments145.zeroReference A N

def FirstMomentBudget : Prop :=
  ∀ (A : IntegerTemplate sieveDimension), A.modulus ≤ 2 ^ (sieveDimension ^ 10) →
    ∀ (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N), ∀ i : Fin sieveDimension,
      (1 - momentError) * Moments145.primeReference A N ≤
        A.singlePrimeMoment (sieveSet A N)
          (weight A N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) i

def castTemplate {k l : ℕ} (h : k = l) (A : IntegerTemplate k) : IntegerTemplate l := h ▸ A
def castGroup {k l : ℕ} (h : k = l) (g : Fin k → Fin 145) : Fin l → Fin 145 := h ▸ g

theorem castTemplate_modulus {k l : ℕ} (h : k = l) (A : IntegerTemplate k) :
    (castTemplate h A).modulus = A.modulus := by cases h; rfl

theorem castTemplate_primeGroupCount {k l : ℕ} (h : k = l) (A : IntegerTemplate k)
    (g : Fin k → Fin 145) :
    Moments145.primeGroupCount (castTemplate h A) (castGroup h g) = Moments145.primeGroupCount A g := by
  cases h
  rfl

theorem castGroup_fiber_card {k l : ℕ} (h : k = l) (g : Fin k → Fin 145) (a : Fin 145) :
    (Moments145.groupFiber (castGroup h g) a).card = (Moments145.groupFiber g a).card := by
  cases h
  rfl

theorem selected_template_gap_of_moment_budgets
    (hzero : ZeroMomentBudget) (hfirstMoment : FirstMomentBudget) (hpair : PairMomentBudget)
    {r L : ℕ} (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (G : Template145.GroupedTemplateConstruction L) (hdim : 145 * L = sieveDimension)
    (hM : M0 ≤ s ⟨r - 1, by omega⟩) : 3 ≤ max_gap r s := by
  let M := s ⟨r - 1, by omega⟩
  let A := castTemplate hdim G.template
  let group := castGroup hdim (Template145.consecutiveGroups L)
  let N := G.sieveParameter M
  have hL : 0 < L := by have := sieveDimension_pos; omega
  have hmodulus : A.modulus = G.template.modulus := castTemplate_modulus hdim G.template
  have hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10) := by
    rw [hmodulus, ← hdim]
    exact G.modulus_le_dyadic (by rw [hdim]; exact sieveDimension_ge_million)
  have hDreal : (G.template.modulus : ℝ) ≤ (2 : ℝ) ^ (sieveDimension ^ 10) := by
    rw [← hmodulus]
    exact_mod_cast hD
  have hS : (1 : ℝ) ≤ Template145.groupTemplateDistanceScale L := by
    exact_mod_cast (Template145.groupTemplateDistanceScale_pos hL)
  have hscale := Threshold.scale_bounds (by exact_mod_cast hM : (M0 : ℝ) ≤ M)
    (by exact_mod_cast G.template.modulus_pos) hDreal hS
  have hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N := by
    have hMone : (1 : ℝ) ≤ M0 := by exact_mod_cast Threshold.one_lt_M0.le
    exact (Real.rpow_le_rpow_of_exponent_le hMone (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)).trans
      (hscale.2.trans hscale.1)
  have hNlarge := thousand_le_of_quarter_le hN
  have hcard : ∀ g, (Moments145.groupFiber group g).card = L := by
    intro g
    rw [castGroup_fiber_card]
    exact Moments145.groupFiber_consecutiveGroups_card L g
  have hcounts : Moments145.primeGroupCount A group =
      Moments145.primeGroupCount G.template (Template145.consecutiveGroups L) :=
    castTemplate_primeGroupCount hdim G.template (Template145.consecutiveGroups L)
  have hpairs : ∀ g, ∀ i ∈ Moments145.groupFiber group g, ∀ j ∈ Moments145.groupFiber group g,
      i ≠ j → A.pairPrimeMoment (sieveSet A N) (weight A N (Moments145.one_lt_of_thousand_le hNlarge)) i j ≤
        Moments145.pairMomentCoefficient * Moments145.pairReference A N := by
    intro g i hi j hj hij
    exact hpair A hD N hN i j hij
  have hpositive := Moments145.actualSieve_groupFirst_pos A hNlarge group (hfirstMoment A hD N hN)
  have hratio := Moments145.actualSieve_groupRatio_of_moment_bounds A hNlarge group L hdim hcard
    (hzero A hD N hN) (hfirstMoment A hD N hN) hpairs
  rw [hcounts] at hpositive hratio
  exact Template145.three_le_max_gap_of_concrete_prime_moments hr s hs hfirst hsum G hdim hM
    (sieveSet A N) (G.finiteSieveWindow_subset_sieveInterval M (modulus A))
    (weight A N (Moments145.one_lt_of_thousand_le hNlarge))
    (fun n hn => weight_nonneg _ _ _ n) hpositive hratio

theorem tailStatement_of_moment_budgets
    (hzero : ZeroMomentBudget) (hfirst : FirstMomentBudget) (hpair : PairMomentBudget) : TailStatement := by
  intro r hr s hs hfirstDenominator hsum hM
  obtain ⟨G⟩ := Template145.exists_actual_template
  exact selected_template_gap_of_moment_budgets hzero hfirst hpair hr s hs hfirstDenominator hsum G
    Template145.actual_dimension hM

theorem tailStatement_of_moments_and_distribution
    (hzero : ZeroMomentBudget) (hfirst : FirstMomentBudget)
    (hmain : PairMainTermBudget) (hdist : SieveModel.PairRootDistribution) : TailStatement :=
  tailStatement_of_moment_budgets hzero hfirst (pairMomentBudget_of_distribution hmain hdist)

end

end Erdos287.ClassicalDI.Dispersion
