import Erdos287.RootDistributionReduction.GammaDispersion.SquareSymmetry
import Erdos287.RootDistributionReduction.GammaDispersion.MainGcdFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap

attribute [local instance] lcmNeZero

theorem finite_matrix_off_ordered (V : Finset ℕ) (F : ℕ → ℕ → ℂ)
    (hF : ∀ m n, F n m = star (F m n)) :
    (∑ m ∈ V, ∑ n ∈ V, if m = n then 0 else F m n) =
      (∑ m ∈ V, ∑ n ∈ V, if n < m then F m n else 0) +
        star (∑ m ∈ V, ∑ n ∈ V, if n < m then F m n else 0) := by
  let S := ∑ m ∈ V, ∑ n ∈ V, if n < m then F m n else 0
  have hsplit : (∑ m ∈ V, ∑ n ∈ V, if m = n then 0 else F m n) =
      S + ∑ m ∈ V, ∑ n ∈ V, if m < n then F m n else 0 := by
    calc
      _ = ∑ m ∈ V, ∑ n ∈ V, ((if n < m then F m n else 0) + (if m < n then F m n else 0)) := by
        apply sum_congr rfl
        intro m hm
        apply sum_congr rfl
        intro n hn
        rcases lt_trichotomy m n with h | h | h
        · have hne : m ≠ n := ne_of_lt h
          have hnot : ¬ n < m := not_lt_of_ge h.le
          simp only [hne, hnot, h, ite_false, ite_true, zero_add]
        · subst n
          simp
        · have hne : m ≠ n := ne_of_gt h
          have hnot : ¬ m < n := not_lt_of_ge h.le
          simp only [hne, hnot, h, ite_false, ite_true, add_zero]
      _ = _ := by simp only [S, sum_add_distrib]
  have hswap : (∑ m ∈ V, ∑ n ∈ V, if m < n then F m n else 0) = star S := by
    rw [sum_comm]
    simp only [S, star_sum]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    by_cases h : n < m
    · simp only [ite_eq_left h]
      exact hF m n
    · simp only [ite_eq_right h, star_zero]
  exact hsplit.trans (congrArg (S + ·) hswap)

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L₀ R₀ : ℕ) (P : Finset (ℕ × ℕ))

def actualGammaPairSquareOrdered (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ V, ∑ n ∈ V with n < m,
    β m * star (β n) * actualGammaSquareColumnNonzero A e hN L₀ R₀ P rPhi r hM w L R m n

theorem actualGammaPairSquareOffDiagonal_ordered (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) :
    actualGammaPairSquareOffDiagonal A e hN L₀ R₀ P rPhi r hM w L R V β =
      actualGammaPairSquareOrdered A e hN L₀ R₀ P rPhi r hM w L R V β +
        star (actualGammaPairSquareOrdered A e hN L₀ R₀ P rPhi r hM w L R V β) := by
  let F := fun m n : ℕ ↦ β m * star (β n) *
    actualGammaSquareColumnNonzero A e hN L₀ R₀ P rPhi r hM w L R m n
  have hF (m n : ℕ) : F n m = star (F m n) := by
    dsimp only [F]
    rw [actualGammaSquareColumn_star A e hN L₀ R₀ P rPhi r hM w L R n m]
    simp only [star_mul, star_star]
    ring
  simpa only [F, actualGammaPairSquareOffDiagonal, actualGammaPairSquareOrdered, sum_filter] using
    finite_matrix_off_ordered V F hF

theorem actualGammaPairSquareOffDiagonal_re (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) :
    (actualGammaPairSquareOffDiagonal A e hN L₀ R₀ P rPhi r hM w L R V β).re =
      2 * (actualGammaPairSquareOrdered A e hN L₀ R₀ P rPhi r hM w L R V β).re := by
  rw [actualGammaPairSquareOffDiagonal_ordered]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

def actualGammaMainGcdColumnNonzero (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (g m n : ℕ) : ℂ :=
  ∑ i : GammaDensityRoot A e hN, ∑ z : GammaDensityRoot A e hN,
    if Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z) = g then
      actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L₀ R₀) i *
        star (actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L₀ R₀) z) *
          periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
            (Nat.lcm (actualDensityModulus i) (actualDensityModulus z))
            (pairDispersionResidue (true, true) (actualDensityModulus i) (actualDensityModulus z)
              (actualDensityResidue i) (actualDensityResidue z) m n) else 0

theorem actualGammaPairSquareOrdered_main_gcd (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) :
    actualGammaPairSquareOrdered A e hN L₀ R₀ P rPhi r hM w L R V β =
      ∑ m ∈ V, ∑ n ∈ V with n < m, ∑ t ∈ (m - n).divisors,
        β m * star (β n) *
          actualGammaMainGcdColumnNonzero A e hN L₀ R₀ P rPhi r hM w L R ((m - n) / t) m n := by
  unfold actualGammaPairSquareOrdered
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  rw [actualGammaSquareColumn_ordered_main_gcd A e hN L₀ R₀ P rPhi r hM w L R m n (mem_filter.mp hn).2]
  exact mul_sum _ _ _

end

end Erdos287.PairPrimeMoment
