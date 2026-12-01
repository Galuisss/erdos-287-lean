import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedCommonReducedCarrier (V : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (V.filter (fun m : ℕ ↦ d ∣ m)).image (fun m : ℕ ↦ m / d)

theorem mem_sharedCommonReducedCarrier (V : Finset ℕ) (d : ℕ) (hd : 0 < d) (n : ℕ) :
    n ∈ sharedCommonReducedCarrier V d ↔ d * n ∈ V := by
  constructor
  · intro hn
    obtain ⟨m, hm, he⟩ := mem_image.mp hn
    have hh := Nat.mul_div_cancel' (mem_filter.mp hm).2
    rw [he] at hh
    exact hh.symm ▸ (mem_filter.mp hm).1
  · intro hn
    exact mem_image.mpr ⟨d * n, mem_filter.mpr ⟨hn, dvd_mul_right d n⟩, Nat.mul_div_cancel_left n hd⟩

theorem sharedCommonReducedCarrier_pos (V : Finset ℕ) (hV : ∀ n ∈ V, 0 < n)
    (d : ℕ) (hd : 0 < d) (n : ℕ) (hn : n ∈ sharedCommonReducedCarrier V d) : 0 < n :=
  Nat.pos_of_mul_pos_left (hV _ ((mem_sharedCommonReducedCarrier V d hd n).mp hn))

theorem sharedCommonTriple_fibre_sum {E : Type*} [AddCommMonoid E]
    (V : Finset ℕ) (hV : ∀ n ∈ V, 0 < n) (d : ℕ) (hd : 0 < d)
    (F : ℕ × (ℕ × ℕ) → E) :
    (∑ p ∈ (sharedCommonTripleCarrier (V ×ˢ V)).filter (fun p ↦ p.1 = d), F p) =
      ∑ m ∈ sharedCommonReducedCarrier V d, ∑ n ∈ sharedCommonReducedCarrier V d,
        if m.Coprime n then F (d, (m, n)) else 0 := by
  have hVP : ∀ p ∈ V ×ˢ V, 0 < p.1 := fun p hp ↦ hV p.1 (mem_product.mp hp).1
  calc
    _ = ∑ mn ∈ (sharedCommonReducedCarrier V d ×ˢ sharedCommonReducedCarrier V d).filter
        (fun mn : ℕ × ℕ ↦ mn.1.Coprime mn.2), F (d, mn) := by
      apply sum_bij (fun (p : ℕ × (ℕ × ℕ)) _ ↦ p.2)
      · intro p hp
        have he := (mem_filter.mp hp).2
        have hc := (sharedCommonTripleCarrier_mem_iff (V ×ˢ V) hVP p.1 p.2.1 p.2.2).mp (mem_filter.mp hp).1
        rw [he] at hc
        exact mem_filter.mpr ⟨mem_product.mpr
          ⟨(mem_sharedCommonReducedCarrier V d hd p.2.1).mpr (mem_product.mp hc.2.2).1,
            (mem_sharedCommonReducedCarrier V d hd p.2.2).mpr (mem_product.mp hc.2.2).2⟩, hc.2.1⟩
      · intro p hp q hq he
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      · intro mn hmn
        have hp := mem_product.mp (mem_filter.mp hmn).1
        refine ⟨(d, mn), mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
        exact (sharedCommonTripleCarrier_mem_iff (V ×ˢ V) hVP d mn.1 mn.2).mpr
          ⟨hd, (mem_filter.mp hmn).2, mem_product.mpr
            ⟨(mem_sharedCommonReducedCarrier V d hd mn.1).mp hp.1,
              (mem_sharedCommonReducedCarrier V d hd mn.2).mp hp.2⟩⟩
      · intro p hp
        exact congrArg F (Prod.ext (mem_filter.mp hp).2 rfl)
    _ = _ := by rw [sum_filter, sum_product]

theorem sharedCommonTriple_sum_fixed_gcd {E : Type*} [AddCommMonoid E]
    (V : Finset ℕ) (hV : ∀ n ∈ V, 0 < n) (B : ℕ) (F : ℕ × (ℕ × ℕ) → E) :
    (∑ p ∈ sharedCommonTripleCarrier (V ×ˢ V), if p.1 ≤ B then F p else 0) =
      ∑ d ∈ Icc 1 B, ∑ m ∈ sharedCommonReducedCarrier V d, ∑ n ∈ sharedCommonReducedCarrier V d,
        if m.Coprime n then F (d, (m, n)) else 0 := by
  let T := (sharedCommonTripleCarrier (V ×ˢ V)).filter (fun p ↦ p.1 ≤ B)
  have hVP : ∀ p ∈ V ×ˢ V, 0 < p.1 := fun p hp ↦ hV p.1 (mem_product.mp hp).1
  have hmap : ∀ p ∈ T, p.1 ∈ Icc 1 B := by
    intro p hp
    have hc := (sharedCommonTripleCarrier_mem_iff (V ×ˢ V) hVP p.1 p.2.1 p.2.2).mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨hc.1, (mem_filter.mp hp).2⟩
  calc
    _ = ∑ p ∈ T, F p := (sum_filter _ _).symm
    _ = ∑ d ∈ Icc 1 B, ∑ p ∈ T.filter (fun p ↦ p.1 = d), F p :=
      (sum_fiberwise_of_maps_to hmap (fun p ↦ F p)).symm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have he : T.filter (fun p ↦ p.1 = d) =
          (sharedCommonTripleCarrier (V ×ˢ V)).filter (fun p ↦ p.1 = d) := by
        ext p
        simp only [T, mem_filter]
        constructor
        · rintro ⟨⟨hp, _⟩, he⟩
          exact ⟨hp, he⟩
        · rintro ⟨hp, he⟩
          refine ⟨⟨hp, ?_⟩, he⟩
          rw [he]
          exact (mem_Icc.mp hd).2
      rw [he]
      exact sharedCommonTriple_fibre_sum V hV d (mem_Icc.mp hd).1 F

theorem sharedCommonSplit_sum {E : Type*} [AddCommMonoid E]
    (d m : ℕ) (hd : 0 < d) (F : ℕ → ℕ → E) :
    F (sharedCommonLeft d m) (sharedCommonRight d m) =
      ∑ dL ∈ d.divisors, if dL = sharedCommonLeft d m then F dL (d / dL) else 0 := by
  have hq : d / sharedCommonLeft d m = sharedCommonRight d m := by
    calc
      _ = (sharedCommonLeft d m * sharedCommonRight d m) / sharedCommonLeft d m :=
        congrArg (fun k : ℕ ↦ k / sharedCommonLeft d m) (sharedCommonLeft_mul_right d m hd.ne').symm
      _ = _ := Nat.mul_div_cancel_left _ (sharedCommonLeft_pos d m)
  symm
  rw [sum_eq_single (sharedCommonLeft d m)]
  · rw [ite_eq_left rfl, hq]
  · intro dL hdL hne
    exact ite_eq_right hne
  · intro hnot
    exact (hnot (Nat.mem_divisors.mpr ⟨sharedCommonLeft_dvd d m hd.ne', hd.ne'⟩)).elim

end
end Erdos287.PairPrimeMoment
