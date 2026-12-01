import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CompatibleClasses
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Costs.FactorFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortCompatibleCarrier (N H : Finset ℕ) (base n₁ : ℕ) : Finset (ℕ × ℕ) :=
  (N ×ˢ H).filter (fun p : ℕ × ℕ ↦ p.1 ≡ n₁ [MOD base])

def sharedShortClassIndex (base D : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 % (base * D), p.2 % D)

def sharedShortClassFibre (N H : Finset ℕ) (base D : ℕ) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (N ×ˢ H).filter (fun p : ℕ × ℕ ↦ sharedShortClassIndex base D p = c)

theorem sharedShortClassFibre_compatible (N H : Finset ℕ) (base D n₁ : ℕ) (c : ℕ × ℕ)
    (hc : c ∈ sharedShortCompatibleClasses base D n₁ ×ˢ range D) :
    (sharedShortCompatibleCarrier N H base n₁).filter (fun p : ℕ × ℕ ↦ sharedShortClassIndex base D p = c) =
      sharedShortClassFibre N H base D c := by
  ext p
  simp only [sharedShortCompatibleCarrier, sharedShortClassFibre, mem_filter]
  constructor
  · rintro ⟨⟨hp, hn⟩, he⟩
    exact ⟨hp, he⟩
  · rintro ⟨hp, he⟩
    refine ⟨⟨hp, ?_⟩, he⟩
    have he₁ : p.1 % (base * D) = c.1 := congrArg Prod.fst he
    have hn := ((Nat.mod_modEq p.1 (base * D)).of_dvd (dvd_mul_right base D)).symm
    rw [he₁] at hn
    exact hn.trans (mem_filter.mp (mem_product.mp hc).1).2

theorem sharedShortClassIndex_mem (N H : Finset ℕ) (base D n₁ : ℕ)
    (hbase : 0 < base) (hD : 0 < D) (p : ℕ × ℕ) (hp : p ∈ sharedShortCompatibleCarrier N H base n₁) :
    sharedShortClassIndex base D p ∈ sharedShortCompatibleClasses base D n₁ ×ˢ range D := by
  refine mem_product.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hbase hD))
  · exact ((Nat.mod_modEq p.1 (base * D)).of_dvd (dvd_mul_right base D)).trans (mem_filter.mp hp).2
  · exact mem_range.mpr (Nat.mod_lt _ hD)

theorem sharedShort_class_cauchy (N H : Finset ℕ) (base D n₁ : ℕ)
    (hbase : 0 < base) (hD : 0 < D) (F : ℕ × ℕ → ℂ) (G : ℕ × ℕ → ℂ)
    (hG : ∀ c ∈ sharedShortCompatibleClasses base D n₁ ×ˢ range D, ‖G c‖ ≤ 1) :
    ‖∑ p ∈ sharedShortCompatibleCarrier N H base n₁, G (sharedShortClassIndex base D p) * F p‖ ^ 2 ≤
      (D : ℝ) ^ 2 * ∑ c ∈ sharedShortCompatibleClasses base D n₁ ×ˢ range D,
        ‖∑ p ∈ sharedShortClassFibre N H base D c, F p‖ ^ 2 := by
  have he : (∑ p ∈ sharedShortCompatibleCarrier N H base n₁, G (sharedShortClassIndex base D p) * F p) =
      ∑ c ∈ sharedShortCompatibleClasses base D n₁ ×ˢ range D,
        G c * ∑ p ∈ sharedShortClassFibre N H base D c, F p := by
    rw [← sum_fiberwise_of_maps_to (fun p hp ↦ sharedShortClassIndex_mem N H base D n₁ hbase hD p hp)
      (fun p ↦ G (sharedShortClassIndex base D p) * F p)]
    apply sum_congr rfl
    intro c hc
    rw [sharedShortClassFibre_compatible N H base D n₁ c hc, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [(mem_filter.mp hp).2]
  rw [he]
  apply (norm_sum_sq_le_card_energy _ _).trans
  apply mul_le_mul
  · exact_mod_cast sharedShortCompatiblePairs_card_le base D n₁ hbase
  · apply sum_le_sum
    intro c hc
    rw [norm_mul]
    simpa only [one_mul] using pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hG c hc) (norm_nonneg _)) 2
  · exact sum_nonneg fun _ _ ↦ sq_nonneg _
  · positivity

theorem sharedShort_class_cauchy_extend (N H : Finset ℕ) (base D n₁ : ℕ)
    (hbase : 0 < base) (hD : 0 < D) (F : ℕ × ℕ → ℂ) (G : ℕ × ℕ → ℂ)
    (hG : ∀ c ∈ sharedShortCompatibleClasses base D n₁ ×ˢ range D, ‖G c‖ ≤ 1) :
    ‖∑ p ∈ sharedShortCompatibleCarrier N H base n₁, G (sharedShortClassIndex base D p) * F p‖ ^ 2 ≤
      (D : ℝ) ^ 2 * ∑ c ∈ range (base * D) ×ˢ range D,
        ‖∑ p ∈ sharedShortClassFibre N H base D c, F p‖ ^ 2 := by
  apply (sharedShort_class_cauchy N H base D n₁ hbase hD F G hG).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg
  · intro c hc
    exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hc).1).1, (mem_product.mp hc).2⟩
  · intro c hc hn
    exact sq_nonneg _

end

end Erdos287.PairPrimeMoment
