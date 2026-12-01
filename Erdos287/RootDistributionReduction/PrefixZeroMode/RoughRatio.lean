import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioMean
import Erdos287.RootDistributionReduction.PrefixZeroMode.CutoffVariation
import Erdos287.RatioAverage.RoughRatio

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage

theorem prefixCoefficient_roughBox {k : ℕ} (B : RoughBox k) (w : ℝ) (A Z J : ℕ) :
    prefixCoefficient J (B.coefficient w A Z) = B.coefficient w A (min Z J) := by
  classical
  funext n
  unfold prefixCoefficient RoughBox.coefficient intervalConvolution
  by_cases hA : A ≤ n <;> by_cases hZ : n ≤ Z <;> by_cases hJ : n ≤ J <;>
    simp [hA, hZ, hJ, le_min_iff]

/-- B2 for the actual fixed-long-variable smooth product windows. -/
theorem smooth_product_ratioMean_bound {k : ℕ} (B : RoughBox k) (hk : k ≤ 7)
    (a : ℕ → ℂ) {v V T : ℝ} (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hT : 1 ≤ T) (t : Fin k → ℝ) (ht : ∀ i, 1 ≤ t i) (hmax : ∀ i, t i ≤ T)
    (hL0 : T ≤ (B.frontLower : ℝ)) (hU0 : (B.frontUpper : ℝ) ≤ 2 * T)
    (hL : ∀ i, t i ≤ B.tailLower i) (hU : ∀ i, (B.tailUpper i : ℝ) ≤ 2 * t i)
    (hprod : T * ∏ i, t i ≤ 2 * V) (hbox : V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A Z r : ℕ) {w₁ w₂ u : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hu : 0 ≤ u)
    (L₁ R₁ L₂ R₂ : ℝ) :
    ratioMean
      (fun n ↦ (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ) * a n)
      (fun n ↦ (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) *
        B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z n) ⌊2 * V⌋₊ H ≤
      9 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  classical
  let w : ℕ → ℂ := fun n ↦ (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ)
  let z : ℕ → ℂ := fun n ↦ (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ)
  let b := B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z
  have hprefix (J : ℕ) : ∀ n ∈ Icc 1 ⌊2 * V⌋₊,
      ‖prefixCoefficient J a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
    intro n hn
    unfold prefixCoefficient
    split_ifs
    · exact ha n hn
    · simp only [norm_zero]
      positivity
  have hB (J : ℕ) (hJ : J ∈ Icc 1 ⌊2 * V⌋₊) (K : ℕ) (hK : K ∈ Icc 1 ⌊2 * V⌋₊) :
      ratioMean (prefixCoefficient J a) (prefixCoefficient K b) ⌊2 * V⌋₊ H ≤
        V ^ 2 * Real.exp (-Real.sqrt v / 2) := by
    dsimp only [b]
    rw [prefixCoefficient_roughBox]
    exact B.ratioMean_bound hk (prefixCoefficient J a) hv hVlower hVupper hT t ht hmax
      hL0 hU0 hL hU hprod hbox H hH (hprefix J) A (min Z K)
  have hw : (∑ J ∈ Icc 1 ⌊2 * V⌋₊, ‖prefixAtom w ⌊2 * V⌋₊ J‖) ≤ 3 :=
    typeILongCutoff_prefixAtom_l1 r hw₁ hu L₁ R₁ _
  have hz : (∑ J ∈ Icc 1 ⌊2 * V⌋₊, ‖prefixAtom z ⌊2 * V⌋₊ J‖) ≤ 3 :=
    typeILongCutoff_prefixAtom_l1 r hw₂ hu L₂ R₂ _
  calc
    _ ≤ (∑ J ∈ Icc 1 ⌊2 * V⌋₊, ‖prefixAtom w ⌊2 * V⌋₊ J‖) *
        (∑ K ∈ Icc 1 ⌊2 * V⌋₊, ‖prefixAtom z ⌊2 * V⌋₊ K‖) *
          (V ^ 2 * Real.exp (-Real.sqrt v / 2)) :=
      weighted_ratioMean_le _ H w z a b _ hB
    _ ≤ 3 * 3 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
      gcongr
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
