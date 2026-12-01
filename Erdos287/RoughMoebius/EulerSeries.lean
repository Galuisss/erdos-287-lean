import Erdos287.RoughMoebius.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! Actual smooth-number Dirichlet sums and finite Euler products. -/

noncomputable section

open Real MeasureTheory Set Finset

namespace Erdos287.RoughMoebius

def powerWeight (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' m n := by rw [Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg]

def primeProduct (P : Finset ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ P with p.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹

def smoothWeight (P : Finset ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Nat.factoredNumbers P then (n : ℝ) ^ (-σ) else 0

lemma smoothWeight_nonneg (P : Finset ℕ) (σ : ℝ) (n : ℕ) : 0 ≤ smoothWeight P σ n := by
  unfold smoothWeight
  split_ifs <;> positivity

lemma smoothWeight_eq (P : Finset ℕ) (σ : ℝ) (n : ℕ) :
    smoothWeight P σ n = (smoothIndicator P n : ℝ) * (n : ℝ) ^ (-σ) := by
  rw [smoothIndicator_eq]
  simp [smoothWeight]

lemma hasSum_smoothWeight (P : Finset ℕ) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (smoothWeight P σ) (primeProduct P σ) := by
  have hprime : ∀ {p : ℕ}, p.Prime → ‖powerWeight σ p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg p.cast_nonneg _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hEuler := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := powerWeight σ) hprime P
  have hSub : HasSum ((fun n : ℕ ↦ (n : ℝ) ^ (-σ)) ∘ (Subtype.val : Nat.factoredNumbers P → ℕ)) (primeProduct P σ) := by
    simpa [powerWeight, primeProduct, Function.comp_def] using! hEuler.2
  have hInd := hasSum_subtype_iff_indicator.mp hSub
  exact hInd.congr_fun (fun n ↦ by simp [smoothWeight, Set.indicator])

lemma finite_smoothWeight_le (P : Finset ℕ) {σ : ℝ} (hσ : 0 < σ) (S : Finset ℕ) :
    ∑ n ∈ S, smoothWeight P σ n ≤ primeProduct P σ :=
  sum_le_hasSum S (fun n _ ↦ smoothWeight_nonneg P σ n) (hasSum_smoothWeight P hσ)

lemma tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hPowEq (n : ℕ) : (n : ℝ) ^ (-σ) = 1 / (n : ℝ) ^ σ := by
    rw [Real.rpow_neg n.cast_nonneg, one_div]
  simp_rw [hPowEq]
  have hsum := Real.summable_one_div_nat_rpow.mpr hσ
  have heq : (∑' n : ℕ, 1 / (n : ℝ) ^ σ) = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ := by
    rw [hsum.tsum_eq_zero_add]
    simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  rw [heq]
  have hn : 0 ≤ σ * ZetaAsymptotics.termTSum σ :=
    mul_nonneg (by linarith) (tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg _ _)
  linarith [ZetaAsymptotics.zeta_limit_aux1 hσ]

lemma primeProduct_le_zeta_bound (P : Finset ℕ) {σ : ℝ} (hσ : 1 < σ) :
    primeProduct P σ ≤ 1 + 1 / (σ - 1) := by
  have hprime : ∀ {p : ℕ}, p.Prime → ‖powerWeight σ p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg p.cast_nonneg _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hEuler := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := powerWeight σ) hprime P
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-σ)) := by
    have hPowEq (n : ℕ) : (n : ℝ) ^ (-σ) = 1 / (n : ℝ) ^ σ := by rw [Real.rpow_neg n.cast_nonneg, one_div]
    simp_rw [hPowEq]
    exact Real.summable_one_div_nat_rpow.mpr hσ
  calc
    _ = ∑' n : Nat.factoredNumbers P, (n.val : ℝ) ^ (-σ) := by
      simpa [powerWeight, primeProduct, Function.comp_def] using! hEuler.2.tsum_eq.symm
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) :=
      Summable.tsum_subtype_le _ _ (fun n ↦ Real.rpow_nonneg n.cast_nonneg _) hsum
    _ ≤ _ := tsum_nat_rpow_neg_le hσ

end Erdos287.RoughMoebius
