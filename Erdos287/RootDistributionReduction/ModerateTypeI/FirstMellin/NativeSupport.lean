import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Native

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap

 theorem typeIFirstNativeB_nonzero_support (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ) (v : ℕ+) (w : ℤ)
    (hB : typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w ≠ 0) :
    v ∈ typeISecondNativeModuli d R H F a b ∧ w ∈ typeISecondNativeFrequencies A R H F a b := by
  classical
  have hn : (typeIFirstNativeFibre R H F a b d A v w).Nonempty := by
    by_contra he
    exact hB (by simp only [typeIFirstNativeB, not_nonempty_iff_eq_empty.mp he, sum_empty])
  obtain ⟨p, hp⟩ := hn
  have hdta := mem_filter.mp hp
  exact ⟨mem_subtype.mpr (mem_image.mpr ⟨p, hdta.1, hdta.2.1⟩),
    mem_image.mpr ⟨p, hdta.1, hdta.2.2⟩⟩

 theorem typeIFirstNativeB_sum_completion (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ)
    (Vs : Finset ℕ+) (Ws : Finset ℤ)
    (hVs : typeISecondNativeModuli d R H F a b ⊆ Vs)
    (hWs : typeISecondNativeFrequencies A R H F a b ⊆ Ws) (G : ℕ+ → ℤ → ℂ) :
    (∑ v ∈ typeISecondNativeModuli d R H F a b, ∑ w ∈ typeISecondNativeFrequencies A R H F a b,
      typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w * G v w) =
      ∑ v ∈ Vs, ∑ w ∈ Ws, typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w * G v w := by
  classical
  rw [← sum_product', ← sum_product']
  apply sum_subset (product_subset_product hVs hWs)
  intro p hp hn
  have hz : typeIFirstNativeB f d R₀ H₀ ξ R H F a b A p.1 p.2 = 0 := by
    by_contra he
    exact hn (mem_product.mpr (typeIFirstNativeB_nonzero_support f d R₀ H₀ ξ R H F a b A p.1 p.2 he))
  simp only [hz, zero_mul]

 theorem typeISecondSource_native_completion (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ)
    (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u : ℕ+) (Cs Vs : Finset ℕ+) (Ws : Finset ℤ)
    (hVs : typeISecondNativeModuli d R H F a b ⊆ Vs)
    (hWs : typeISecondNativeFrequencies A R H F a b ⊆ Ws) :
    typeISecondSource ψ g D C u (typeISecondNativeModuli d R H F a b)
      (typeISecondNativeFrequencies A R H F a b) Cs
      (fun v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w) =
      typeISecondSource ψ g D C u Vs Ws Cs
        (fun v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w) := by
  exact typeIFirstNativeB_sum_completion f d R₀ H₀ ξ R H F a b A Vs Ws hVs hWs
    (fun v w ↦ ∑ c ∈ Cs, typeISecondCellCount ψ g D C u v c w)

end

end Erdos287.PairPrimeMoment
