import Erdos287.RootDistributionReduction.TotientMain.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients ZeroMomentMellin SinglePrimeMoment EulerFactors

def excludedPrimes (W q : ℕ) : Finset (OutsidePrime W) := by
  classical
  exact q.primeFactors.subtype (fun p ↦ p.Prime ∧ ¬p ∣ W)

@[simp] theorem mem_excludedPrimes {W q : ℕ} (hq : q ≠ 0) (p : OutsidePrime W) :
    p ∈ excludedPrimes W q ↔ (p : ℕ) ∣ q := by
  classical
  simp only [excludedPrimes, Finset.mem_subtype, Nat.mem_primeFactors]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨p.property.1, h, hq⟩⟩

def outsidePrimeMulEquiv (W q : ℕ) (hq : q ≠ 0) :
    OutsidePrime (W * q) ≃ {p : OutsidePrime W // p ∉ excludedPrimes W q} where
  toFun p := ⟨⟨p, p.property.1, fun h ↦ p.property.2 (dvd_mul_of_dvd_left h q)⟩,
    fun h ↦ p.property.2 (dvd_mul_of_dvd_right ((mem_excludedPrimes hq _).mp h) W)⟩
  invFun p := ⟨p.1, p.1.property.1, fun h ↦ (p.1.property.1.dvd_mul.mp h).elim
    p.1.property.2 (fun hq' ↦ p.2 ((mem_excludedPrimes hq _).mpr hq'))⟩
  left_inv _ := rfl
  right_inv _ := rfl

def eulerProduct {n : ℕ} (W : ℕ) (N : ℝ) (s t : Fin n → ℝ) : ℂ :=
  ∏' p : OutsidePrime W, primeLocalFactor p ((p : ℝ) - 1)
    (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j))

def excludedProduct {n : ℕ} (W q : ℕ) (N : ℝ) (s t : Fin n → ℝ) : ℂ :=
  ∏ p ∈ excludedPrimes W q, primeLocalFactor p ((p : ℝ) - 1)
    (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j))

/-- Removing the actual prime divisors of `q` from the absolutely convergent product. -/
theorem eulerProduct_mul_exclusion {n W q : ℕ} {N : ℝ} (hN : 1 < N) (hq : q ≠ 0)
    (s t : Fin n → ℝ) :
    eulerProduct W N s t = excludedProduct W q N s t * eulerProduct (W * q) N s t := by
  let F := fun p : OutsidePrime W ↦ primeLocalFactor p ((p : ℝ) - 1)
    (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j))
  have hc : HasProd (fun p : {p : OutsidePrime W // p ∉ excludedPrimes W q} ↦ F p.1)
      (eulerProduct (W * q) N s t) :=
    (outsidePrimeMulEquiv W q hq).hasProd_iff.mp
      (totientEuler_hasProd (W := W * q) hN s t).multipliable.hasProd
  exact (((excludedPrimes W q).hasProd F).mul_compl hc).tprod_eq

theorem primeLocalFactor_sub_one_norm_le {n p : ℕ} (hp : p.Prime)
    {N : ℝ} (hN : 1 < N) (s t : Fin n → ℝ) :
    ‖primeLocalFactor p ((p : ℝ) - 1)
      (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)) - 1‖ ≤ 3 * n / (p - 1 : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hz (j : Fin n) := (BFMCoefficients.mellinShift_re_pos hN (s j)).le
  have ht (j : Fin n) := (BFMCoefficients.mellinShift_re_pos hN (t j)).le
  have hsum := sum_coordinate_norm
    (fun j ↦ norm_primePower_le hp1 (hz j))
    (fun j ↦ norm_primePower_le hp1 (ht j))
    (fun j ↦ norm_primePower_le hp1 (show 0 ≤ (mellinShift N (s j) + mellinShift N (t j)).re by
      simpa only [Complex.add_re] using add_nonneg (hz j) (ht j)))
  unfold primeLocalFactor localFactor
  rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
    mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / ((p : ℝ) - 1) by positivity)

theorem excludedProduct_sub_one_norm_le {n W q : ℕ} {N : ℝ} (hN : 1 < N)
    (s t : Fin n → ℝ) :
    ‖excludedProduct W q N s t - 1‖ ≤
      Real.exp (∑ p ∈ excludedPrimes W q, 3 * n / ((p : ℝ) - 1)) - 1 := by
  classical
  let f := fun p : OutsidePrime W ↦ primeLocalFactor p ((p : ℝ) - 1)
    (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)) - 1
  have h := (excludedPrimes W q).norm_prod_one_add_sub_one_le f
  have he : (∏ p ∈ excludedPrimes W q, (1 + f p)) = excludedProduct W q N s t := by
    apply Finset.prod_congr rfl
    intro p hp
    dsimp only [f]
    ring
  rw [he] at h
  exact h.trans (sub_le_sub_right (Real.exp_le_exp.mpr (Finset.sum_le_sum fun p hp ↦
    primeLocalFactor_sub_one_norm_le p.property.1 hN s t)) 1)

theorem eulerProduct_exclusion_error {n W q : ℕ} {N : ℝ} (hN : 1 < N)
    (hv : 1 ≤ Real.log N) (hq : q ≠ 0) (s t : Fin n → ℝ) :
    ‖eulerProduct W N s t - eulerProduct (W * q) N s t‖ ≤
      (Real.exp (∑ p ∈ excludedPrimes W q, 3 * n / ((p : ℝ) - 1)) - 1) *
        (1 + Real.log N) ^ (12 * n) := by
  rw [eulerProduct_mul_exclusion hN hq, ← sub_one_mul, norm_mul]
  exact mul_le_mul (excludedProduct_sub_one_norm_le hN s t)
    (totientEulerProduct_norm_le (W := W * q) hN hv s t) (norm_nonneg _)
    ((norm_nonneg _).trans (excludedProduct_sub_one_norm_le hN s t))

end

end Erdos287.PairPrimeMoment.TotientMain
