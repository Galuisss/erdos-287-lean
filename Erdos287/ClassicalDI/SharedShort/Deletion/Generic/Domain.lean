import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.Region

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

abbrev Index := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

noncomputable def Region.domain {ι : Type*} (R : Region ι) : Finset Index :=
  (Finset.Icc 1 R.uMax).sigma fun u => R.moduli.sigma fun s =>
    (R.progression false u s).sigma fun _ => R.progression true u s

noncomputable def Region.diagonal {ι : Type*} (R : Region ι) : Finset Index :=
  R.domain.filter fun z => z.2.2.1 = z.2.2.2

noncomputable def Region.commonMultiple {ι : Type*} (R : Region ι) (p : ℕ) : Finset Index :=
  R.domain.filter fun z => p ∣ z.2.2.1 ∧ p ∣ z.2.2.2

noncomputable def Region.indexWeight {ι : Type*} (R : Region ι) (z : Index) : ℝ :=
  R.weight z.1 z.2.1 z.2.2.1 z.2.2.2

theorem Region.sum_domain {ι : Type*} (R : Region ι) (f : Index → ℝ) :
    ∑ z ∈ R.domain, f z = ∑ u ∈ Finset.Icc 1 R.uMax, ∑ s ∈ R.moduli,
      ∑ n₁ ∈ R.progression false u s, ∑ n₂ ∈ R.progression true u s,
        f ⟨u, s, n₁, n₂⟩ := by
  simp only [Region.domain, Finset.sum_sigma]

theorem Region.domain_second_moment {ι : Type*} (R : Region ι) :
    ∑ z ∈ R.domain, R.indexWeight z ^ 2 ≤
      R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  simpa only [R.sum_domain, Region.indexWeight] using R.second_moment

theorem Region.weighted_subset_sq {ι : Type*} (R : Region ι) (T : Finset Index)
    (hT : T ⊆ R.domain) :
    (∑ z ∈ T, R.indexWeight z) ^ 2 ≤
      (T.card : ℝ) * R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) R.indexWeight
  have hc' : (∑ z ∈ T, R.indexWeight z) ^ 2 ≤
      (T.card : ℝ) * ∑ z ∈ T, R.indexWeight z ^ 2 := by simpa using hc
  calc
    _ ≤ (T.card : ℝ) * ∑ z ∈ T, R.indexWeight z ^ 2 := hc'
    _ ≤ (T.card : ℝ) * (R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ))) :=
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hT
        (fun _ _ _ => sq_nonneg _)).trans R.domain_second_moment) (Nat.cast_nonneg _)
    _ = _ := by ring

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
