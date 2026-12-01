import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FinitePoisson
import Erdos287.RootDistributionReduction.GammaDispersion.Residues

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem unitPairResidueWeight_eq_singletons (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V : Finset ℕ) (β : ℕ → ℂ) (z : ZMod (Nat.lcm q₁ q₂)) :
    unitPairResidueWeight q₁ q₂ c₁ c₂ V V β β z =
    ∑ m ∈ V, ∑ n ∈ V, β m * star (β n) *
      unitPairResidueWeight q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) z := by
  simp only [unitPairResidueWeight, unitShortColumn, sum_singleton, one_mul,
    star_sum, star_mul, sum_mul, mul_sum]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  ring

theorem periodicSchwartzFrequency_sum_pairs (ψ : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q]
    (V : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℕ → ZMod q → ℂ) (h : ℤ) :
    periodicSchwartzFrequency ψ q (fun z ↦ ∑ m ∈ V, ∑ n ∈ V, β m * star (β n) * F m n z) h =
    ∑ m ∈ V, ∑ n ∈ V, β m * star (β n) * periodicSchwartzFrequency ψ q (F m n) h := by
  unfold periodicSchwartzFrequency
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro z hz
  ring

theorem unitDoubleSchwartzFrequency_eq_singletons (ψ : 𝓢(ℝ, ℂ)) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    unitDoubleSchwartzFrequency ψ q₁ q₂ c₁ c₂ V V β β h =
    ∑ m ∈ V, ∑ n ∈ V, β m * star (β n) *
      unitDoubleSchwartzFrequency ψ q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) h := by
  simp_rw [unitDoubleSchwartzFrequency_eq_periodic ψ q₁ q₂ c₁ c₂ hc₁ hc₂]
  have he : unitPairResidueWeight q₁ q₂ c₁ c₂ V V β β =
      fun z ↦ ∑ m ∈ V, ∑ n ∈ V, β m * star (β n) *
        unitPairResidueWeight q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) z :=
    funext (unitPairResidueWeight_eq_singletons q₁ q₂ c₁ c₂ V β)
  rw [he]
  exact periodicSchwartzFrequency_sum_pairs ψ _ V β _ h

variable {ι : Type*} [Fintype ι] (q : ι → ℕ) [∀ i, NeZero (q i)]
  (c : ι → ℕ) (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)

def finiteUnitCarrierTermFrequency (mode : Bool × Bool) (ψ : 𝓢(ℝ, ℂ)) (h : ℤ) : ℂ :=
  ∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V,
    β m * star (β n) * pairDispersionFrequency mode ψ (q i) (q z) (c i) (c z) m n h

theorem finiteUnitCarrierSchwartzFrequency_four_terms (hc : ∀ i, (c i).Coprime (q i))
    (ψ : 𝓢(ℝ, ℂ)) (h : ℤ) :
    finiteUnitCarrierSchwartzFrequency q c C V β ψ h =
    finiteUnitCarrierTermFrequency q c C V β (true, true) ψ h -
    finiteUnitCarrierTermFrequency q c C V β (true, false) ψ h -
    finiteUnitCarrierTermFrequency q c C V β (false, true) ψ h +
    finiteUnitCarrierTermFrequency q c C V β (false, false) ψ h := by
  unfold finiteUnitCarrierSchwartzFrequency finiteUnitCarrierTermFrequency
  simp_rw [unitDoubleSchwartzFrequency_eq_singletons ψ _ _ _ _ (hc _) (hc _) V β h,
    unitDoubleSchwartzFrequency_four_terms ψ _ _ _ _ _ _ (hc _) (hc _) h]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]

theorem finiteUnitCarrierTermFrequency_summable (mode : Bool × Bool) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (finiteUnitCarrierTermFrequency q c C V β mode ψ) := by
  apply summable_sum
  intro i hi
  apply summable_sum
  intro z hz
  apply Summable.mul_left
  apply summable_sum
  intro m hm
  apply summable_sum
  intro n hn
  exact (pairDispersionFrequency_summable mode ψ (q i) (q z) (c i) (c z) m n).mul_left _

end

end Erdos287.PairPrimeMoment
