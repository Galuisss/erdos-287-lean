import Erdos287.BFMCoefficients.Finite
import Erdos287.BFMCoefficients.NumericalBudget
import Erdos287.BFMCoefficients.MellinCoefficients

/-! Concrete BFM coefficients for the fixed Erdős 287 sieve parameters. -/

namespace Erdos287

noncomputable section

open BFMCoefficients

attribute [local irreducible] sieveDimension

theorem sieveKernelH_coefficient_budget :
    (sieveDimension : ℝ) * sieveKernelH * Real.log (sieveDimension + 1) ≤ 1 := by
  have hk : (2 : ℝ) ≤ sieveDimension := by
    exact_mod_cast (Nat.le_trans (by decide : 2 ≤ 26) sieveDimension_ge_26)
  have hkpos : (0 : ℝ) < sieveDimension := by linarith
  have hlam : 0 < sieveLambda := lt_trans (by norm_num) sieveLambda_gt
  have hlog : Real.log ((sieveDimension : ℝ) + 1) ≤ 2 * sieveLambda := by
    calc
      _ ≤ Real.log (2 * (sieveDimension : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + sieveLambda := by
        rw [Real.log_mul (by norm_num) hkpos.ne']
        rfl
      _ ≤ 2 * sieveLambda := by
        have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hk
        change Real.log 2 ≤ sieveLambda at h2
        linarith
  calc
    _ ≤ (sieveDimension : ℝ) * sieveKernelH * (2 * sieveLambda) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg hkpos.le sieveKernelH_pos.le)
    _ = 9 * sieveDelta / 5 := by
      unfold sieveKernelH
      field_simp
      ring
    _ ≤ 1 := by norm_num [sieveDelta]

/-- The actual finite BFM divisor coefficients used by the sieve. -/
def sieveCoefficients (N : ℝ) (hN : 1 < N) : (Fin sieveDimension → ℕ) →₀ ℝ :=
  coefficients sieveDimension sieveKernelH sieveDelta N sieveKernelH_pos hN

theorem sieveCoefficients_apply (N : ℝ) (hN : 1 < N) (d : Fin sieveDimension → ℕ) :
    sieveCoefficients N hN d =
      (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
        ∑ j : Fin sieveDimension → Fin sieveDimension,
          if sieveKernelH * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ sieveDelta then
            ∏ i, smoothPrimitive sieveKernelH (j i) (Real.log (d i) / Real.log N)
          else 0 := rfl

theorem sieveCoefficients_support {N : ℝ} (hN : 1 < N) {d : Fin sieveDimension → ℕ}
    (hd : d ∈ (sieveCoefficients N hN).support) :
    (∀ i, 0 < d i) ∧ ((∏ i, d i : ℕ) : ℝ) ≤ N ^ sieveDelta :=
  coefficients_support sieveKernelH_pos hN hd

theorem abs_sieveCoefficients_le_one (N : ℝ) (hN : 1 < N) (d : Fin sieveDimension → ℕ) :
    |sieveCoefficients N hN d| ≤ 1 :=
  abs_coefficient_le_one sieveKernelH_pos hN sieveKernelH_coefficient_budget d

theorem sieveCoefficients_mellin_inverse (N : ℝ) (hN : 1 < N) (d : Fin sieveDimension → ℕ) :
    (sieveCoefficients N hN d : ℂ) =
      ∫ s, coefficientMellinIntegrand sieveDimension sieveKernelH sieveDelta N d s :=
  coefficient_mellin_inverse sieveDimension sieveKernelH_pos sieveDelta N d

theorem sieveCoefficients_pair_mellin_factorization (N : ℝ) (hN : 1 < N)
    (r : (Fin sieveDimension → ℕ) → (Fin sieveDimension → ℕ) → ℝ) :
    let lam := sieveCoefficients N hN
    ((∑ d ∈ lam.support, ∑ e ∈ lam.support, lam d * lam e * r d e : ℝ) : ℂ) =
      ∫ z : (Fin sieveDimension → ℝ) × (Fin sieveDimension → ℝ),
        (kernelMellinDensity sieveDimension sieveKernelH sieveDelta z.1 *
          kernelMellinDensity sieveDimension sieveKernelH sieveDelta z.2) *
          ∑ d ∈ lam.support, ∑ e ∈ lam.support, (r d e : ℂ) * divisorMellinFactor N d z.1 *
            divisorMellinFactor N e z.2 :=
  coefficients_pair_mellin_factorization sieveDimension sieveKernelH_pos hN r

/-- The concrete Maynard square weight, with the finite BFM support. -/
def sieveSquareWeight (N : ℝ) (hN : 1 < N) (a : Fin sieveDimension → ℕ) (n : ℕ) : ℝ :=
  MaynardSieve.squareWeight a (sieveCoefficients N hN) n

theorem sieveSquareWeight_nonneg (N : ℝ) (hN : 1 < N)
    (a : Fin sieveDimension → ℕ) (n : ℕ) : 0 ≤ sieveSquareWeight N hN a n :=
  MaynardSieve.squareWeight_nonneg _ _ _

theorem sieveSquareWeight_eq_weight (N : ℝ) (hN : 1 < N)
    (a : Fin sieveDimension → ℕ) (n : ℕ) :
    sieveSquareWeight N hN a n = MaynardSieve.weight a (sieveCoefficients N hN) n :=
  (MaynardSieve.weight_eq_squareWeight a (sieveCoefficients N hN) n).symm

end

end Erdos287
