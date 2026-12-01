import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRoughBox
import Erdos287.RootDistributionReduction.PrefixZeroMode.RoughCoprimeRatio

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

theorem roughArithmetic_dyadic_apply (w : ℝ) (f : ArithmeticFunction ℝ) (a n : ℕ) :
    (roughArithmetic w (dyadicArithmeticFactor f a) n : ℂ) =
      if n ∈ Ico (2 ^ a) (2 ^ (a + 1)) then (roughArithmetic w f n : ℂ) else 0 := by
  change ((if RoughMoebius.isRough w 1 n then
    (if n ∈ Ico (2 ^ a) (2 ^ (a + 1)) then f n else 0) else 0 : ℝ) : ℂ) = _
  by_cases hr : RoughMoebius.isRough w 1 n <;> by_cases hn : n ∈ Ico (2 ^ a) (2 ^ (a + 1)) <;>
    simp [roughArithmetic_apply, hr, hn]

/-- B2 for the literal selected HB short convolution and its original second dyadic cut. -/
theorem hbBoxRight_smooth_coprime_ratioMean_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) (α : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (hα : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖α n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (D r : ℕ) (hD : 1 ≤ D) {w₁ w₂ u : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hu : 0 ≤ u)
    (L₁ R₁ L₂ R₂ : ℝ) :
    ratioMean
      (fun n ↦ (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ) * α n)
      (fun n ↦ (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) *
        (if n.Coprime D then
          (roughArithmetic (Real.exp (v ^ (1 / 4 : ℝ)))
            (dyadicArithmeticFactor (hbBoxRight U j box selection) a) n : ℂ) else 0)) ⌊2 * V⌋₊ H ≤
      9 * (D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  obtain ⟨kind, cap, hcap, heq⟩ := hbBoxRight_roughBox U j box selection e
  let B := roughBoxOfData kind (fun i ↦ 2 ^ box (e i).val) cap
  let T : ℝ := (2 : ℝ) ^ box (e 0).val
  let t : Fin k → ℝ := fun i ↦ (2 : ℝ) ^ box (e i.succ).val
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht (i : Fin k) : 1 ≤ t i := one_le_pow₀ (by norm_num)
  have htm (i : Fin k) : t i ≤ T := pow_le_pow_right₀ (by norm_num) (hmax i.succ)
  have hupper (i : Fin (k + 1)) : (cap i : ℝ) ≤ 2 * (2 : ℝ) ^ box (e i).val := by
    have hh := (hcap i).trans (Nat.sub_le (2 ^ (box (e i).val + 1)) 1)
    have hh' : (cap i : ℝ) ≤ (2 : ℝ) ^ (box (e i).val + 1) := by exact_mod_cast hh
    simpa only [pow_succ, mul_comm] using hh'
  have hprod' : T * ∏ i, t i ≤ 2 * V := by
    simpa only [T, t, Fin.prod_univ_succ] using hprod
  have hbox' : V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i := by
    simpa only [T, t, Fin.prod_univ_succ, mul_assoc] using hbox
  have hβ : (fun n ↦ (roughArithmetic (Real.exp (v ^ (1 / 4 : ℝ)))
      (dyadicArithmeticFactor (hbBoxRight U j box selection) a) n : ℂ)) =
      B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) (2 ^ a) (2 ^ (a + 1) - 1) := by
    funext n
    rw [roughArithmetic_dyadic_apply]
    have hnEq := heq (Real.exp (v ^ (1 / 4 : ℝ))) (2 ^ a) (2 ^ (a + 1) - 1) n
    have hp : 0 < (2 : ℕ) ^ (a + 1) := Nat.two_pow_pos _
    by_cases hn : n ∈ Ico (2 ^ a) (2 ^ (a + 1))
    · have hwin : 2 ^ a ≤ n ∧ n ≤ 2 ^ (a + 1) - 1 := by have hh := mem_Ico.mp hn; omega
      simpa only [ite_eq_left hn, ite_eq_left hwin] using hnEq
    · have hwin : ¬(2 ^ a ≤ n ∧ n ≤ 2 ^ (a + 1) - 1) := by
        intro hh
        exact hn (mem_Ico.mpr ⟨hh.1, by omega⟩)
      simpa only [ite_eq_right hn, ite_eq_right hwin] using hnEq
  have hβn (n : ℕ) := congrFun hβ n
  simp_rw [hβn]
  exact smooth_coprime_product_ratioMean_bound B hk α hv hVlower hVupper hT t ht htm
    (by simp only [B, roughBoxOfData, T, Nat.cast_pow, Nat.cast_ofNat]; exact le_rfl)
    (hupper 0) (fun i ↦ by simp only [B, roughBoxOfData, t, Nat.cast_pow, Nat.cast_ofNat]; exact le_rfl)
    (fun i ↦ hupper i.succ) hprod' hbox' H hH hα (2 ^ a) (2 ^ (a + 1) - 1) D r hD hw₁ hw₂ hu L₁ R₁ L₂ R₂

end

end Erdos287.PairPrimeMoment
