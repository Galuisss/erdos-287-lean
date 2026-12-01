import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Square

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 theorem typeIFirstPrincipalPhase_mul_zero (d c u r h n : ℕ) (A : ℤ)
    (hu : ¬ u.Coprime (d ^ 2 * r * c)) :
    typeIFirstPrincipalPhase d c A (u * n) r h = 0 := by
  classical
  unfold typeIFirstPrincipalPhase
  split_ifs with hq
  · have hn : ¬ IsUnit ((u * n : ℕ) : ZMod (d ^ 2 * r * c)) := by
      intro hn
      exact hu (Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime _ _).mp hn)).1
    exact ite_eq_right hn
  · rfl

 theorem typeIFirstNativeKernel_mul_zero (c u v n : ℕ) (w : ℤ) (hu : ¬ u.Coprime (v * c)) :
    typeIFirstNativeKernel c (u * n) v w = 0 := by
  classical
  unfold typeIFirstNativeKernel
  split_ifs with hq
  · have hn : ¬ IsUnit ((u * n : ℕ) : ZMod (v * c)) := by
      intro hn
      exact hu (Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime _ _).mp hn)).1
    exact ite_eq_right hn
  · rfl

 theorem typeIFirstPrincipalCarrier_coprime_filter (d c u n : ℕ) (A : ℤ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (C : ℕ × ℕ → ℂ) :
    (∑ p ∈ typeIFirstRowCarrier (R.filter (fun r ↦ u.Coprime (d ^ 2 * r * c))) H F α β,
      C p * typeIFirstPrincipalPhase d c A (u * n) p.1 p.2) =
      ∑ p ∈ typeIFirstRowCarrier R H F α β,
        C p * typeIFirstPrincipalPhase d c A (u * n) p.1 p.2 := by
  classical
  have hset : typeIFirstRowCarrier (R.filter (fun r ↦ u.Coprime (d ^ 2 * r * c))) H F α β =
      (typeIFirstRowCarrier R H F α β).filter (fun p ↦ u.Coprime (d ^ 2 * p.1 * c)) := by
    ext p
    simp only [typeIFirstRowCarrier, mem_filter, mem_product]
    tauto
  rw [hset]
  apply sum_subset (filter_subset _ _)
  intro p hp hnot
  have hu : ¬ u.Coprime (d ^ 2 * p.1 * c) := fun hu ↦ hnot (mem_filter.mpr ⟨hp, hu⟩)
  rw [typeIFirstPrincipalPhase_mul_zero d c u p.1 p.2 n A hu, mul_zero]

 theorem typeIFirstPrincipalMellinRow_coprime_filter (f : ArithmeticFunction ℂ) (d c u n : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) :
    typeIFirstPrincipalMellinRow f d R₀ H₀ ξ (R.filter (fun r ↦ u.Coprime (d ^ 2 * r * c))) H F α β c A (u * n) =
      typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A (u * n) :=
  typeIFirstPrincipalCarrier_coprime_filter d c u n A R H F α β _

end

end Erdos287.PairPrimeMoment
