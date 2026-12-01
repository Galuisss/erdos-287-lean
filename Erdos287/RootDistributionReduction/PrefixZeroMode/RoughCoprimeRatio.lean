import Erdos287.RootDistributionReduction.PrefixZeroMode.CoprimeRatio
import Erdos287.RootDistributionReduction.PrefixZeroMode.RoughRatio

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

theorem roughBox_coprime_ratioMean_bound {k : ℕ} (B : RoughBox k) (hk : k ≤ 7)
    (a : ℕ → ℂ) {v V T : ℝ} (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hT : 1 ≤ T) (t : Fin k → ℝ) (ht : ∀ i, 1 ≤ t i) (hmax : ∀ i, t i ≤ T)
    (hL0 : T ≤ (B.frontLower : ℝ)) (hU0 : (B.frontUpper : ℝ) ≤ 2 * T)
    (hL : ∀ i, t i ≤ B.tailLower i) (hU : ∀ i, (B.tailUpper i : ℝ) ≤ 2 * t i)
    (hprod : T * ∏ i, t i ≤ 2 * V) (hbox : V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A Z D : ℕ) (hD : 1 ≤ D) :
    ratioMean a (fun n ↦ if n.Coprime D then
      B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z n else 0) ⌊2 * V⌋₊ H ≤
      (D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  have hv0 : 0 ≤ v := by linarith
  have hV1 : 1 ≤ V := (Real.one_le_exp (by linarith : 0 ≤ v / 15)).trans hVlower
  have hTpos : 0 < T := by linarith
  have hprod1 : 1 ≤ ∏ i, t i := one_le_prod₀ (fun i hi ↦ ht i)
  have hTV : T ≤ 2 * V := (le_mul_of_one_le_right hTpos.le hprod1).trans hprod
  have htwoT : 2 * T ≤ Real.exp v := (by linarith : 2 * T ≤ 4 * V).trans
    (four_mul_support_le_exp (by linarith) hVupper)
  have hfront1 : 1 ≤ B.frontLower := by exact_mod_cast hT.trans hL0
  have htail1 (i : Fin k) : 1 ≤ B.tailLower i := by exact_mod_cast (ht i).trans (hL i)
  have hfrontlog : Real.log B.frontUpper ≤ v := by
    by_cases hzero : B.frontUpper = 0
    · simpa only [hzero, Nat.cast_zero, Real.log_zero] using hv0
    · have hh := Real.log_le_log (show (0 : ℝ) < B.frontUpper by exact_mod_cast (show 0 < B.frontUpper by omega))
        (hU0.trans htwoT)
      simpa only [Real.log_exp] using hh
  have htaillog (i : Fin k) : Real.log (B.tailUpper i) ≤ v := by
    by_cases hzero : B.tailUpper i = 0
    · simpa only [hzero, Nat.cast_zero, Real.log_zero] using hv0
    · have hh := Real.log_le_log (show (0 : ℝ) < B.tailUpper i by exact_mod_cast (show 0 < B.tailUpper i by omega))
        ((hU i).trans ((mul_le_mul_of_nonneg_left (hmax i) (by norm_num)).trans htwoT))
      simpa only [Real.log_exp] using hh
  apply ratioMean_coprime_bound_of_b3 a (B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z)
    hv hV1 hVupper H hH ha _ _ D hD
  · intro n hn
    exact B.norm_coefficient_le hk hv0 hfront1 htail1 hfrontlog htaillog A Z n
      (by have := (mem_Icc.mp hn).1; omega)
  · intro q _hq hq χ hχ d hd
    exact B.characterSum_b3 hk hv hVlower hVupper hT t ht hmax hL0 hU0 hL hU hprod hbox
      χ hχ hq d hd A Z ⌊2 * V⌋₊

theorem prefixCoefficient_coprime (J D : ℕ) (b : ℕ → ℂ) :
    prefixCoefficient J (fun n ↦ if n.Coprime D then b n else 0) =
      fun n ↦ if n.Coprime D then prefixCoefficient J b n else 0 := by
  funext n
  dsimp only [prefixCoefficient]
  split_ifs <;> rfl

theorem smooth_coprime_product_ratioMean_bound {k : ℕ} (B : RoughBox k) (hk : k ≤ 7)
    (a : ℕ → ℂ) {v V T : ℝ} (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hT : 1 ≤ T) (t : Fin k → ℝ) (ht : ∀ i, 1 ≤ t i) (hmax : ∀ i, t i ≤ T)
    (hL0 : T ≤ (B.frontLower : ℝ)) (hU0 : (B.frontUpper : ℝ) ≤ 2 * T)
    (hL : ∀ i, t i ≤ B.tailLower i) (hU : ∀ i, (B.tailUpper i : ℝ) ≤ 2 * t i)
    (hprod : T * ∏ i, t i ≤ 2 * V) (hbox : V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A Z D r : ℕ) (hD : 1 ≤ D) {w₁ w₂ u : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hu : 0 ≤ u)
    (L₁ R₁ L₂ R₂ : ℝ) :
    ratioMean
      (fun n ↦ (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ) * a n)
      (fun n ↦ (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) *
        (if n.Coprime D then B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z n else 0)) ⌊2 * V⌋₊ H ≤
      9 * (D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  let w : ℕ → ℂ := fun n ↦ (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ)
  let z : ℕ → ℂ := fun n ↦ (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ)
  let b : ℕ → ℂ := fun n ↦ if n.Coprime D then B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z n else 0
  have hprefix (J : ℕ) : ∀ n ∈ Icc 1 ⌊2 * V⌋₊,
      ‖prefixCoefficient J a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
    intro n hn
    unfold prefixCoefficient
    split_ifs
    · exact ha n hn
    · simp only [norm_zero]; positivity
  have hB (J : ℕ) (hJ : J ∈ Icc 1 ⌊2 * V⌋₊) (K : ℕ) (hK : K ∈ Icc 1 ⌊2 * V⌋₊) :
      ratioMean (prefixCoefficient J a) (prefixCoefficient K b) ⌊2 * V⌋₊ H ≤
        (D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
    dsimp only [b]
    rw [prefixCoefficient_coprime, prefixCoefficient_roughBox]
    exact roughBox_coprime_ratioMean_bound B hk (prefixCoefficient J a) hv hVlower hVupper hT t ht hmax
      hL0 hU0 hL hU hprod hbox H hH (hprefix J) A (min Z K) D hD
  have hw := typeILongCutoff_prefixAtom_l1 r hw₁ hu L₁ R₁ ⌊2 * V⌋₊
  have hz := typeILongCutoff_prefixAtom_l1 r hw₂ hu L₂ R₂ ⌊2 * V⌋₊
  calc
    _ ≤ (∑ J ∈ Icc 1 ⌊2 * V⌋₊, ‖prefixAtom w ⌊2 * V⌋₊ J‖) *
        (∑ K ∈ Icc 1 ⌊2 * V⌋₊, ‖prefixAtom z ⌊2 * V⌋₊ K‖) *
          ((D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2))) :=
      weighted_ratioMean_le _ H w z a b _ hB
    _ ≤ 3 * 3 * ((D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2))) := by
      gcongr
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
