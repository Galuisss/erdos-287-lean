import Erdos287.ClassicalDI.TypeI.Smoothing.Point
import Erdos287.RootDistributionReduction.ModerateTypeI.JointBoundary

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualTypeIJointSharp {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (U V : Finset ℕ)
    (α β : ℕ → ℂ) (L R X Y : ℝ) : ℂ :=
  ∑ v ∈ V, β v * ∑ u ∈ U, α u *
    (typeIRealSharp L R u * typeIRealSharp X Y ((u : ℝ) * v) : ℝ) *
      actualUnitPointOnPairs A e N hN f S (u * v)

def actualTypeIJointSmooth {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (r : ℕ) (wM wX : ℝ)
    (U V : Finset ℕ) (α β : ℕ → ℂ) (L R X Y : ℝ) : ℂ :=
  ∑ v ∈ V, β v * ∑ u ∈ U, α u *
    (typeIJointCutoff r wM wX L R X Y u v : ℝ) * actualUnitPointOnPairs A e N hN f S (u * v)

theorem actualTypeIJointSharp_sub_smooth {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (r : ℕ) (wM wX : ℝ)
    (U V : Finset ℕ) (α β : ℕ → ℂ) (L R X Y : ℝ) :
    actualTypeIJointSharp A e N hN f S U V α β L R X Y -
      actualTypeIJointSmooth A e N hN f S r wM wX U V α β L R X Y =
      ∑ v ∈ V, β v * ∑ u ∈ U, α u * (typeIJointError r wM wX L R X Y u v : ℂ) *
        actualUnitPointOnPairs A e N hN f S (u * v) := by
  simp only [actualTypeIJointSharp, actualTypeIJointSmooth, ← sum_sub_distrib, ← mul_sub,
    typeIJointError, Complex.ofReal_sub]
  apply sum_congr rfl
  intro v hv
  congr 1
  apply sum_congr rfl
  intro u hu
  ring

theorem actualTypeIJointSmoothing_error_M0 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ sieveDimension) (hH' : H + 1 ≤ 3000000000000000000)
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (r : ℕ) {wM wX : ℝ} (hwM : 0 < wM) (hwX : 0 < wX)
    (U V : Finset ℕ) (α β : ℕ → ℂ) (L R X Y C : ℝ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hV : ∀ v ∈ V, 0 < v)
    (hα : ∀ v ∈ V, ∀ u ∈ U, L < u → (u : ℝ) ≤ R →
      X < (u : ℝ) * v → (u : ℝ) * v ≤ Y → ‖α u‖ ≤ C)
    (T₀ : ℕ) (hTN : (T₀ : ℝ) ≤ 40 * N) (hYT : Y ≤ A.primeForm (e (.inl 0)) T₀) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ‖actualTypeIJointSharp A e N hN1 f S U V α β L R X Y -
      actualTypeIJointSmooth A e N hN1 f S r wM wX U V α β L R X Y‖ ≤
      C * N ^ (4 / (10 : ℝ) ^ 18) *
        ∑ v ∈ V, ‖β v‖ * (2 * wM + 2 * wX / v + 4) := by
  classical
  intro hN1
  have hN0 := Threshold.pos_of_quarter_le hN
  rw [actualTypeIJointSharp_sub_smooth]
  have hinner (v : ℕ) (hv : v ∈ V) :
      ‖∑ u ∈ U, α u * (typeIJointError r wM wX L R X Y u v : ℂ) *
        actualUnitPointOnPairs A e N hN1 f S (u * v)‖ ≤
        C * N ^ (4 / (10 : ℝ) ^ 18) * (2 * wM + 2 * wX / v + 4) := by
    calc
      _ ≤ ∑ u ∈ U, ‖α u * (typeIJointError r wM wX L R X Y u v : ℂ) *
          actualUnitPointOnPairs A e N hN1 f S (u * v)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ U, C * N ^ (4 / (10 : ℝ) ^ 18) * typeIJointError r wM wX L R X Y u v := by
        apply sum_le_sum
        intro u hu
        by_cases he : typeIJointError r wM wX L R X Y u v = 0
        · simp only [he, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero, le_refl]
        · have hI : L < (u : ℝ) ∧ (u : ℝ) ≤ R ∧ X < (u : ℝ) * v ∧ (u : ℝ) * v ≤ Y := by
            by_contra hn
            exact he (typeIJointError_zero_of_not_mem r hwM hwX hn)
          have hprod0 : 1 ≤ u * v := by
            have hu0 : 0 < u := by exact_mod_cast hL.trans_lt hI.1
            exact Nat.succ_le_of_lt (Nat.mul_pos hu0 (hV v hv))
          have hprodT : u * v ≤ A.primeForm (e (.inl 0)) T₀ := by
            exact_mod_cast hI.2.2.2.trans hYT
          have hp := actualUnitPointOnPairs_bound_M0 A e hD hN f hf hH hH' T hT S hS
            (u * v) T₀ hprod0 hprodT hTN
          have he0 := (typeIJointError_bounds r hwM hwX L R X Y u v).1
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he0]
          calc
            _ ≤ C * typeIJointError r wM wX L R X Y u v * N ^ (4 / (10 : ℝ) ^ 18) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hα v hv u hu hI.1 hI.2.1 hI.2.2.1 hI.2.2.2) he0) hp
                (norm_nonneg _) (mul_nonneg hC he0)
            _ = _ := by ring
      _ = C * N ^ (4 / (10 : ℝ) ^ 18) * ∑ u ∈ U, typeIJointError r wM wX L R X Y u v := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (typeIJointError_sum_bound r hwM hwX hL hR hX hY
        (by exact_mod_cast hV v hv) U) (by positivity)
  calc
    _ ≤ ∑ v ∈ V, ‖β v * ∑ u ∈ U, α u * (typeIJointError r wM wX L R X Y u v : ℂ) *
        actualUnitPointOnPairs A e N hN1 f S (u * v)‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ V, ‖β v‖ * (C * N ^ (4 / (10 : ℝ) ^ 18) * (2 * wM + 2 * wX / v + 4)) := by
      apply sum_le_sum
      intro v hv
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hinner v hv) (norm_nonneg _)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      ring

end
end Erdos287.ClassicalDI.TypeI
