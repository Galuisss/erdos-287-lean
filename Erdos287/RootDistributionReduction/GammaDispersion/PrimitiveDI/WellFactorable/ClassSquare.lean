import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassCauchy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SourceRegroup
import Erdos287.RootDistributionReduction.SmoothColumnExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem finiteClass_norm_square_eq {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (K : Finset κ)
    (c : ι → κ) (F : ι → ℂ) (hmap : ∀ i ∈ S, c i ∈ K) :
    ((∑ k ∈ K, ‖∑ i ∈ S.filter (fun i ↦ c i = k), F i‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ (S ×ˢ S).filter (fun p : ι × ι ↦ c p.1 = c p.2), F p.1 * star (F p.2) := by
  let C := (S ×ˢ S).filter (fun p : ι × ι ↦ c p.1 = c p.2)
  have hC : ∀ p ∈ C, c p.1 ∈ K := fun p hp ↦ hmap p.1 (mem_product.mp (mem_filter.mp hp).1).1
  have he (k : κ) : C.filter (fun p : ι × ι ↦ c p.1 = k) =
      S.filter (fun i ↦ c i = k) ×ˢ S.filter (fun i ↦ c i = k) := by
    ext p
    simp only [C, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hp, hq⟩, hpq⟩, hpw⟩
      exact ⟨⟨hp, hpw⟩, hq, hpq.symm.trans hpw⟩
    · rintro ⟨⟨hp, hpw⟩, hq, hqw⟩
      exact ⟨⟨⟨hp, hq⟩, hpw.trans hqw.symm⟩, hpw⟩
  calc
    _ = ∑ k ∈ K, ∑ i ∈ S.filter (fun i ↦ c i = k),
        ∑ j ∈ S.filter (fun j ↦ c j = k), F i * star (F j) := by
      simp only [complex_finset_sum, complex_norm_sq, star_sum, mul_sum, sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [sum_comm]
    _ = ∑ k ∈ K, ∑ p ∈ C.filter (fun p : ι × ι ↦ c p.1 = k), F p.1 * star (F p.2) := by
      apply sum_congr rfl
      intro k hk
      rw [he, sum_product]
    _ = _ := sum_fiberwise_of_maps_to hC _

theorem sharedShortClassSquare_eq_pairs (N H : Finset ℕ) (base D : ℕ)
    (hbase : 0 < base) (hD : 0 < D) (F : ℕ × ℕ → ℂ) :
    ((∑ c ∈ range (base * D) ×ˢ range D,
      ‖∑ p ∈ sharedShortClassFibre N H base D c, F p‖ ^ 2 : ℝ) : ℂ) =
      ∑ np ∈ typeIISharedPairs N (base * D), ∑ hp ∈ typeIISharedPairs H D,
        F (np.1, hp.1) * star (F (np.2, hp.2)) := by
  have hmap : ∀ p ∈ N ×ˢ H, sharedShortClassIndex base D p ∈ range (base * D) ×ˢ range D := by
    intro p hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hbase hD)),
      mem_range.mpr (Nat.mod_lt _ hD)⟩
  simp only [sharedShortClassFibre]
  trans ∑ p ∈ ((N ×ˢ H) ×ˢ (N ×ˢ H)).filter
    (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ sharedShortClassIndex base D p.1 = sharedShortClassIndex base D p.2),
      F p.1 * star (F p.2)
  · convert finiteClass_norm_square_eq (N ×ˢ H) (range (base * D) ×ˢ range D)
      (sharedShortClassIndex base D) F hmap using 1
    apply congrArg (fun w : ℝ ↦ (w : ℂ))
    apply sum_congr rfl
    intro c hc
    apply congrArg (fun w : ℂ ↦ ‖w‖ ^ 2)
    apply sum_congr
    · ext p
      simp only [mem_filter]
    · intro p hp
      rfl
  · trans ∑ p ∈ typeIISharedPairs N (base * D) ×ˢ typeIISharedPairs H D,
      F (p.1.1, p.2.1) * star (F (p.1.2, p.2.2))
    ·
      apply sum_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      · intro p hp
        have hi := mem_filter.mp hp
        have hp₁ := mem_product.mp (mem_product.mp hi.1).1
        have hp₂ := mem_product.mp (mem_product.mp hi.1).2
        have hn : p.1.1 ≡ p.2.1 [MOD base * D] := congrArg Prod.fst hi.2
        have hh : p.1.2 ≡ p.2.2 [MOD D] := congrArg Prod.snd hi.2
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp₁.1, hp₂.1⟩, hn⟩,
          mem_filter.mpr ⟨mem_product.mpr ⟨hp₁.2, hp₂.2⟩, hh⟩⟩
      · intro p hp q hq he
        rcases p with ⟨⟨n, h⟩, ⟨n', h'⟩⟩
        rcases q with ⟨⟨m, k⟩, ⟨m', k'⟩⟩
        simp only [Prod.mk.injEq] at he ⊢
        tauto
      · intro p hp
        have hn := mem_filter.mp (mem_product.mp hp).1
        have hh := mem_filter.mp (mem_product.mp hp).2
        refine ⟨((p.1.1, p.2.1), (p.1.2, p.2.2)), mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
        · exact mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp hn.1).1, (mem_product.mp hh.1).1⟩,
            mem_product.mpr ⟨(mem_product.mp hn.1).2, (mem_product.mp hh.1).2⟩⟩
        · exact Prod.ext hn.2 hh.2
      · intro p hp
        rfl
    · rw [sum_product]

theorem sharedShortSquaredKernelSource_eq_class_squares (c v : ℕ+) (u r : ℕ)
    (N H : Finset ℕ) (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) :
    sharedShortSquaredKernelSource c v u r N H (base * J) J β τ z y scale =
      ((∑ a ∈ range (base * J) ×ˢ range J,
        ‖∑ p ∈ sharedShortClassFibre N H base J a,
          sharedShortFourierColumn β τ z y p.1 p.2 *
            Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) (scale * p.2)
              (((u * r : ℕ) : ZMod (DIPoisson.cellModulus v c)) * (p.1 : ZMod (DIPoisson.cellModulus v c)))‖ ^ 2 : ℝ) : ℂ) := by
  rw [sharedShortClassSquare_eq_pairs N H base J hbase hJ]
  unfold sharedShortSquaredKernelSource
  apply sum_congr rfl
  intro np hnp
  apply sum_congr rfl
  intro hp hhp
  simp only [sharedShortPairWeight, star_mul]
  ring

end

end Erdos287.PairPrimeMoment
