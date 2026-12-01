import Erdos287.RootDistributionReduction.ModerateTypeI.CenteredPoint
import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoffCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def actualTypeILongSharp {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (U V : Finset ℕ) (α β : ℕ → ℂ) (L R : ℕ → ℕ) : ℂ :=
  ∑ v ∈ V, β v * ∑ u ∈ U, α u *
    (if L v < u ∧ u ≤ R v then (1 : ℂ) else 0) * actualUnitPointOnPairs A e N hN f S (u * v)

def actualTypeILongSmooth {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (r : ℕ) (w : ℝ) (U V : Finset ℕ)
    (α β : ℕ → ℂ) (L R : ℕ → ℕ) : ℂ :=
  ∑ v ∈ V, β v * ∑ u ∈ U, α u * (typeILongCutoff r w (L v) (R v) u : ℂ) *
    actualUnitPointOnPairs A e N hN f S (u * v)

theorem actualTypeILongSharp_sub_smooth {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (r : ℕ) (w : ℝ) (U V : Finset ℕ)
    (α β : ℕ → ℂ) (L R : ℕ → ℕ) :
    actualTypeILongSharp A e N hN f S U V α β L R -
      actualTypeILongSmooth A e N hN f S r w U V α β L R =
      ∑ v ∈ V, β v * ∑ u ∈ U, α u * (typeILongError r w (L v) (R v) u : ℂ) *
        actualUnitPointOnPairs A e N hN f S (u * v) := by
  classical
  simp only [actualTypeILongSharp, actualTypeILongSmooth, ← sum_sub_distrib,
    ← mul_sub, typeILongError, Complex.ofReal_sub]
  apply sum_congr rfl
  intro v hv
  congr 1
  apply sum_congr rfl
  intro u hu
  split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero] <;> ring

theorem actualTypeILongSmoothing_error_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ sieveDimension) (hH' : H + 1 ≤ 3000000000000000000)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ typeIWFCarrier N ×ˢ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (r : ℕ) {w : ℝ} (hw : 0 < w) (U V : Finset ℕ) (α β : ℕ → ℂ) (L R : ℕ → ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hα : ∀ v ∈ V, ∀ u ∈ U, L v < u → u ≤ R v → ‖α u‖ ≤ C)
    (T : ℕ) (hTN : (T : ℝ) ≤ 10 * N)
    (hproducts : ∀ v ∈ V, ∀ u ∈ U, L v < u → u ≤ R v →
      1 ≤ u * v ∧ u * v ≤ A.primeForm (e (.inl 0)) T) :
    ‖actualTypeILongSharp A e N hN f S U V α β L R -
      actualTypeILongSmooth A e N hN f S r w U V α β L R‖ ≤
        C * N ^ (4 / (10 : ℝ) ^ 18) * (2 * w + 2) * ∑ v ∈ V, ‖β v‖ := by
  classical
  rw [actualTypeILongSharp_sub_smooth]
  have hN0 := pos_of_M26_quarter_le hN
  have hinner (v : ℕ) (hv : v ∈ V) :
      ‖∑ u ∈ U, α u * (typeILongError r w (L v) (R v) u : ℂ) *
        actualUnitPointOnPairs A e N hN f S (u * v)‖ ≤ C * N ^ (4 / (10 : ℝ) ^ 18) * (2 * w + 2) := by
    calc
      _ ≤ ∑ u ∈ U, ‖α u * (typeILongError r w (L v) (R v) u : ℂ) *
          actualUnitPointOnPairs A e N hN f S (u * v)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ U, C * N ^ (4 / (10 : ℝ) ^ 18) * |typeILongError r w (L v) (R v) u| := by
        apply sum_le_sum
        intro u hu
        by_cases he : typeILongError r w (L v) (R v) u = 0
        · simp only [he, Complex.ofReal_zero, mul_zero, zero_mul, abs_zero, norm_zero, le_refl]
        · have hI : L v < u ∧ u ≤ R v := by
            by_contra hh
            exact he (typeILongError_eq_zero_of_not_mem r hw (L v) (R v) u hh)
          have hp := hproducts v hv u hu hI.1 hI.2
          have hb := actualUnitPointOnPairs_bound_M26 A e hD hN f hf hH hH' S hS
            (u * v) T hp.1 hp.2 hTN
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc
            _ ≤ C * |typeILongError r w (L v) (R v) u| * N ^ (4 / (10 : ℝ) ^ 18) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hα v hv u hu hI.1 hI.2) (abs_nonneg _)) hb
                (norm_nonneg _) (mul_nonneg hC (abs_nonneg _))
            _ = _ := by ring
      _ = C * N ^ (4 / (10 : ℝ) ^ 18) * ∑ u ∈ U, |typeILongError r w (L v) (R v) u| := by
        rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (typeILongError_sum_bound r hw (L v) (R v) U) (by positivity)
  calc
    _ ≤ ∑ v ∈ V, ‖β v * ∑ u ∈ U, α u * (typeILongError r w (L v) (R v) u : ℂ) *
        actualUnitPointOnPairs A e N hN f S (u * v)‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ V, ‖β v‖ * (C * N ^ (4 / (10 : ℝ) ^ 18) * (2 * w + 2)) := by
      apply sum_le_sum
      intro v hv
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hinner v hv) (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

end

end Erdos287.PairPrimeMoment
