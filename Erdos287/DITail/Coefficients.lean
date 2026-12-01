import Erdos287.DIZeroFrequency.Block
import Erdos287.DITail.Block

namespace Erdos287.DITail

noncomputable section
open Finset

/-- The actual coefficient square mass, on the signed `n` index set. -/
def coefficientMass (Us Vs : Finset ℕ+) (F : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℝ :=
  ∑ u ∈ Us, ∑ v ∈ Vs, ∑ n ∈ F, ‖B u v n‖ ^ 2

def coefficientL1 (Us Vs : Finset ℕ+) (F : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℝ :=
  ∑ u ∈ Us, ∑ v ∈ Vs, ∑ n ∈ F, ‖B u v n‖

theorem coefficientMass_nonneg (Us Vs : Finset ℕ+) (F : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    0 ≤ coefficientMass Us Vs F B :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem cellL1_eq (Us Vs : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    cellL1 Us Vs F Cs B = (Cs.card : ℝ) * coefficientL1 Us Vs F B := by
  simp only [cellL1, DIPoisson.blockCells, sum_product, coefficientL1,
    sum_const, nsmul_eq_mul, mul_sum]

/-- A convenient polynomial form of the finite-dimensional Cauchy bound. -/
theorem coefficientL1_le (Us Vs : Finset ℕ+) (F : Finset ℤ)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) {X : ℝ} (hX : 1 ≤ X)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * X)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * X) (hF : (F.card : ℝ) ≤ 2 * X) :
    coefficientL1 Us Vs F B ≤ 3 * X ^ 2 * Real.sqrt (coefficientMass Us Vs F B) := by
  let J := Us ×ˢ (Vs ×ˢ F)
  let A : ℕ+ × (ℕ+ × ℤ) → ℝ := fun p ↦ ‖B p.1 p.2.1 p.2.2‖
  have hmass : (∑ p ∈ J, A p ^ 2) = coefficientMass Us Vs F B := by
    simp only [J, A, sum_product, coefficientMass]
  have hl1 : (∑ p ∈ J, A p) = coefficientL1 Us Vs F B := by
    simp only [J, A, sum_product, coefficientL1]
  have hU := DIZeroFrequency.card_pnat_le Us (by linarith : 0 ≤ 2 * X) hUs
  have hV := DIZeroFrequency.card_pnat_le Vs (by linarith : 0 ≤ 2 * X) hVs
  have hcard : (J.card : ℝ) ≤ 8 * X ^ 3 := by
    simp only [J, card_product, Nat.cast_mul]
    calc
      _ ≤ (2 * X) * ((2 * X) * (2 * X)) := by gcongr
      _ = _ := by ring
  have hlarge : 8 * X ^ 3 ≤ (3 * X ^ 2) ^ 2 := by
    have hp := pow_le_pow_right₀ hX (show 3 ≤ 4 by omega)
    nlinarith [pow_nonneg (by linarith : 0 ≤ X) 3]
  have hcauchy := sum_mul_sq_le_sq_mul_sq J (fun _ ↦ (1 : ℝ)) A
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hmass, hl1] at hcauchy
  have hsq : coefficientL1 Us Vs F B ^ 2 ≤
      (3 * X ^ 2 * Real.sqrt (coefficientMass Us Vs F B)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (coefficientMass_nonneg Us Vs F B)]
    exact hcauchy.trans (mul_le_mul_of_nonneg_right (hcard.trans hlarge) (coefficientMass_nonneg Us Vs F B))
  exact (sq_le_sq₀ (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity)).mp hsq

end

end Erdos287.DITail
