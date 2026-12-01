import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFinite

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortMobius_pair_kernel_split {ι : Type*} [Fintype ι]
    (Ccf C : ι → ℂ) (rs : ι → ℕ) (hrs : ∀ i, 0 < rs i) (V : Finset ℕ) (β : ℕ → ℂ)
    (mask : ι → ι → ℕ → ℕ → Prop) (G : ι → ι → Prop) (B s : ℕ)
    (hC : ∀ i z, Ccf i * star (Ccf z) = if G i z then (C i * star (C z)) *
      (sharedShortMobiusCutoff B s (rs i * rs z) + sharedShortMobiusRemainder B s (rs i * rs z)) else 0)
    (K : ι → ι → ℕ → ℕ → ℂ) :
    (∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
      if mask i z m n then (Ccf i * star (Ccf z)) * (β m * star (β n)) * K i z m n else 0) =
      (∑ ℓ ∈ Icc 1 B, (ArithmeticFunction.moebius ℓ : ℂ) *
        ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
          if (mask i z m n ∧ G i z) ∧ ℓ ∣ rs i * rs z ∧ ℓ ∣ s then
            (C i * star (C z)) * (β m * star (β n)) * K i z m n else 0) +
      ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
        if mask i z m n ∧ G i z then
          sharedShortMobiusRemainder B s (rs i * rs z) * (C i * star (C z)) *
            (β m * star (β n)) * K i z m n else 0 := by
  let T : Finset ((ι × ι) × (ℕ × ℕ)) := (univ ×ˢ univ) ×ˢ (V ×ˢ V)
  let a := fun p : (ι × ι) × (ℕ × ℕ) ↦
    (C p.1.1 * star (C p.1.2)) * (β p.2.1 * star (β p.2.2)) * K p.1.1 p.1.2 p.2.1 p.2.2
  let gate := fun p : (ι × ι) × (ℕ × ℕ) ↦ mask p.1.1 p.1.2 p.2.1 p.2.2 ∧ G p.1.1 p.1.2
  have he := sharedShortMobius_finite_split T B s (fun p ↦ rs p.1.1 * rs p.1.2)
    (fun p _ ↦ Nat.mul_pos (hrs p.1.1) (hrs p.1.2)) gate a
  calc
    _ = ∑ p ∈ T, @ite ℂ (gate p) (Classical.propDecidable (gate p))
        ((sharedShortMobiusCutoff B s (rs p.1.1 * rs p.1.2) +
          sharedShortMobiusRemainder B s (rs p.1.1 * rs p.1.2)) * a p) 0 := by
      simp only [T, a, gate, sum_product]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      rw [hC i z]
      by_cases hmask : mask i z m n <;> by_cases hg : G i z <;>
        simp only [hmask, hg, ite_true, ite_false, and_true, and_false, false_and, true_and, zero_mul]
      ring
    _ = _ := he
    _ = _ := by
      simp only [T, a, gate, sum_product]
      congr 1
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      split_ifs <;> ring

end
end Erdos287.PairPrimeMoment
