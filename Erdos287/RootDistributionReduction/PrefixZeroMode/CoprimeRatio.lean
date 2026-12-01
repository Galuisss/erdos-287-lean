import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioScalar
import Erdos287.RatioAverage.RoughRatio
import Erdos287.ProgressionDivisors.Packing

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

theorem ratioMean_coprime_bound_of_b3 (a b : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v) (hV : 1 ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (hb : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖b n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (hsmall : ∀ (r : ℕ) [NeZero r], r ≤ ⌊Real.exp (Real.sqrt v)⌋₊ →
      ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ d : ℕ, 1 ≤ d →
        ‖characterSum (Icc 1 ⌊2 * V⌋₊) (fun n ↦ if n.Coprime d then b n else 0) χ‖ ≤
          (1000000000000000 * V * (2 + v) ^ 40 * b3Decay v) * (d.divisors.card : ℝ) ^ 2)
    (D : ℕ) (hD : 1 ≤ D) :
    ratioMean a (fun n ↦ if n.Coprime D then b n else 0) ⌊2 * V⌋₊ H ≤
      (D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  let C : ℝ := (D.divisors.card : ℝ) ^ 2
  have hτ : (1 : ℝ) ≤ D.divisors.card := by
    exact_mod_cast one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega : D ≠ 0)⟩
  have hC : 1 ≤ C := by dsimp only [C]; nlinarith
  have hC0 : 0 < C := by linarith
  have hCC : (C : ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
  let b' : ℕ → ℂ := fun n ↦ (C : ℂ)⁻¹ * (if n.Coprime D then b n else 0)
  have hcinv : ‖(C : ℂ)⁻¹‖ = 1 / C := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hC0.le, one_div]
  have hb' : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖b' n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
    intro n hn
    have hm : ‖(if n.Coprime D then b n else 0 : ℂ)‖ ≤ ‖b n‖ := by split_ifs <;> simp
    calc
      _ = (1 / C) * ‖(if n.Coprime D then b n else 0 : ℂ)‖ := by
        dsimp only [b']
        rw [norm_mul, hcinv]
      _ ≤ 1 * ‖b n‖ := mul_le_mul ((div_le_one hC0).mpr hC) hm (norm_nonneg _) (by norm_num)
      _ ≤ _ := by simpa only [one_mul] using hb n hn
  have hsmall' (r : ℕ) [NeZero r] (hr : r ≤ ⌊Real.exp (Real.sqrt v)⌋₊)
      (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) (d : ℕ) (hd : 1 ≤ d) :
      ‖characterSum (Icc 1 ⌊2 * V⌋₊) (fun n ↦ if n.Coprime d then b' n else 0) χ‖ ≤
        (1000000000000000 * V * (2 + v) ^ 40 * b3Decay v) * (d.divisors.card : ℝ) ^ 2 := by
    have hfun : (fun n ↦ if n.Coprime d then b' n else 0) =
        fun n ↦ (C : ℂ)⁻¹ * (if n.Coprime (D * d) then b n else 0) := by
      funext n
      dsimp only [b']
      by_cases hnd : n.Coprime d
      · by_cases hnD : n.Coprime D
        · simp only [ite_eq_left hnd, ite_eq_left hnD, ite_eq_left (hnD.mul_right hnd)]
        · have hp : ¬n.Coprime (D * d) := fun h ↦ hnD (h.of_dvd_right (dvd_mul_right D d))
          simp only [ite_eq_left hnd, ite_eq_right hnD, ite_eq_right hp, mul_zero]
      · have hp : ¬n.Coprime (D * d) := fun h ↦ hnd (h.of_dvd_right (dvd_mul_left d D))
        simp only [ite_eq_right hnd, ite_eq_right hp, mul_zero]
    rw [hfun, characterSum_mul_left, norm_mul, hcinv]
    have hτprod : ((D * d).divisors.card : ℝ) ^ 2 ≤ C * (d.divisors.card : ℝ) ^ 2 := by
      have hh : ((D * d).divisors.card : ℝ) ≤ (D.divisors.card : ℝ) * d.divisors.card := by
        exact_mod_cast ProgressionDivisors.card_divisors_mul_le D d
      simpa only [C, mul_pow] using pow_le_pow_left₀ (by positivity) hh 2
    have hK : 0 ≤ 1000000000000000 * V * (2 + v) ^ 40 * b3Decay v := by
      exact mul_nonneg (by positivity) (b3Decay_nonneg v)
    calc
      _ ≤ (1 / C) * ((1000000000000000 * V * (2 + v) ^ 40 * b3Decay v) *
          (C * (d.divisors.card : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left ((hsmall r hr χ hχ (D * d) (one_le_mul hD hd)).trans
          (mul_le_mul_of_nonneg_left hτprod hK)) (by positivity)
      _ = _ := by field_simp
  have hbound := ratioMean_bound_of_b3 a b' hv hV hVupper H hH ha hb' hsmall'
  have he : (fun n ↦ if n.Coprime D then b n else 0) = fun n ↦ (C : ℂ) * b' n := by
    funext n
    dsimp only [b']
    rw [← mul_assoc, mul_inv_cancel₀ hCC, one_mul]
  rw [he]
  calc
    _ ≤ ‖(C : ℂ)‖ * ratioMean a b' ⌊2 * V⌋₊ H := ratioMean_mul_right_le a b' (C : ℂ) _ H
    _ ≤ C * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hC0.le]
      exact mul_le_mul_of_nonneg_left hbound hC0.le

end

end Erdos287.PairPrimeMoment
