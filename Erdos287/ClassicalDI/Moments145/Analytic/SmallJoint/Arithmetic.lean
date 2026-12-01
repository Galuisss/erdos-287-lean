import Erdos287.SinglePrimeMoment.SmallJointArithmetic
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.SmallJoint
import Erdos287.ClassicalDI.Moments145.Analytic.Single.LogWeight

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

attribute [local irreducible] sieveDimension M0

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic.Single
open KernelData.Coefficients MaynardSieve

theorem coefficient_mass_sq_of_small_support_M0 {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (lam : (Fin sieveDimension → ℕ) →₀ ℝ)
    (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j)
    (hsupport : ∀ d ∈ lam.support, ((∏ j, d j : ℕ) : ℝ) ≤ N ^ (1 / 1000 : ℝ))
    (hcoeff : ∀ d ∈ lam.support, |lam d| ≤ 1) :
    (∑ d ∈ lam.support, |lam d|) ^ 2 ≤ N ^ (3 / 1000 : ℝ) :=
  coefficient_mass_sq_of_small_support sieveDimension_pos (one_lt_of_quarter_le hN) lam hpos hsupport hcoeff
    (zeroMoment_logarithmic_loss hN)

theorem logPrimeMoment_error_of_small_support_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N)
    (lam : (Fin sieveDimension → ℕ) →₀ ℝ) (i : Fin sieveDimension)
    (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j)
    (hsupport : ∀ d ∈ lam.support, ((∏ j, d j : ℕ) : ℝ) ≤ N ^ (1 / 1000 : ℝ))
    (hcoeff : ∀ d ∈ lam.support, |lam d| ≤ 1) (hmarked : ∀ d ∈ lam.support, d i = 1) :
    |logPrimeMoment A (preSieveCutoff sieveDimension) L R lam i -
      ((R : ℝ) - L) * singlePrimeMain A (preSieveCutoff sieveDimension) lam i| ≤ N ^ (98 / 100 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_quarter_le hN
  have hQ : ∀ d ∈ lam.support, ∀ f ∈ lam.support,
      primeModulus A (preSieveCutoff sieveDimension) i d f ≤ A.primeForm i L := by
    intro d hd f hf
    have hlcm := lcm_product_le_support_product d f (hpos d hd) (hpos f hf)
    have hW := (Single.arithmetic_scales_M0 A hD hN).1
    have hq : (divisorModulus A (preSieveCutoff sieveDimension) d f : ℝ) ≤ L := by
      unfold divisorModulus
      simp only [Nat.cast_mul]
      calc
        _ ≤ N ^ (1 / 1000 : ℝ) * (N ^ (1 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ)) :=
          mul_le_mul hW ((by exact_mod_cast hlcm : ((∏ j, Nat.lcm (d j) (f j) : ℕ) : ℝ) ≤
            ((∏ j, d j : ℕ) : ℝ) * ((∏ j, f j : ℕ) : ℝ)).trans
              (mul_le_mul (hsupport d hd) (hsupport f hf) (by positivity) (by positivity))) (by positivity) (by positivity)
        _ ≤ N := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
          exact (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)).trans_eq (Real.rpow_one N)
        _ ≤ _ := hNL
    have hqn : divisorModulus A (preSieveCutoff sieveDimension) d f ≤ L := by exact_mod_cast hq
    change A.primeSlopes i * divisorModulus A (preSieveCutoff sieveDimension) d f ≤ A.primeSlopes i * L + 1
    exact (Nat.mul_le_mul_left _ hqn).trans (Nat.le_succ _)
  have hL : Real.exp 128 ≤ (A.primeForm i L : ℝ) := by
    have hv : (128 : ℝ) ≤ Real.log N := by
      have ht := Threshold.two_pow_le_log_of_quarter_le (e := 7) (by have hp := pow_pos sieveDimension_pos 10; omega) hN
      norm_num at ht
      exact ht
    exact ((Real.le_log_iff_exp_le hN0).mp hv).trans
      (hNL.trans (by exact_mod_cast (primeForm_gt_variable A i L).le))
  have herr := logPrimeMoment_error_of_marked_support A (preSieveCutoff sieveDimension) L R lam i hLR hpos hmarked hL hQ
  have hLE : primeProgressionError (A.primeForm i L) ≤ N ^ (972 / 1000 : ℝ) :=
    Single.primeProgressionError_endpoint_M0 A hD hN
      (by exact_mod_cast (show 1 ≤ A.primeForm i L by have := primeForm_gt_variable A i L; omega))
      (Single.primeForm_endpoint_le_M0 A hD hN i L ((by exact_mod_cast hLR : (L : ℝ) ≤ R).trans hRN))
  have hRE : primeProgressionError (A.primeForm i R) ≤ N ^ (972 / 1000 : ℝ) :=
    Single.primeProgressionError_endpoint_M0 A hD hN
      (by exact_mod_cast (show 1 ≤ A.primeForm i R by have := primeForm_gt_variable A i R; omega))
      (Single.primeForm_endpoint_le_M0 A hD hN i R hRN)
  have htwo : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (Single.arithmetic_scales_M0 A hD hN).2.2
  have hE : primeProgressionError (A.primeForm i L) + primeProgressionError (A.primeForm i R) ≤ N ^ (973 / 1000 : ℝ) := by
    calc
      _ ≤ 2 * N ^ (972 / 1000 : ℝ) := by linarith
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (972 / 1000 : ℝ) := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  apply herr.trans
  calc
    _ ≤ N ^ (973 / 1000 : ℝ) * N ^ (3 / 1000 : ℝ) :=
      mul_le_mul hE (coefficient_mass_sq_of_small_support_M0 hN lam hpos hsupport hcoeff) (sq_nonneg _) (by positivity)
    _ = N ^ (976 / 1000 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)

theorem sieve_smallJoint_logPrimeMoment_error_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (y : ℕ)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N) :
    let U := preSieveCutoff sieveDimension
    let lam := jointSmallCoefficients e (preSieveModulus U A.modulus) y KernelData.kernelH δ (δ ^ 2) N
      KernelData.kernelH_pos (by norm_num [δ]) (one_lt_of_quarter_le hN)
    |logPrimeMoment A U L R lam (e (.inl 0)) - ((R : ℝ) - L) * singlePrimeMain A U lam (e (.inl 0))| ≤
      N ^ (98 / 100 : ℝ) := by
  dsimp only
  apply logPrimeMoment_error_of_small_support_M0 A hD hN L R hNL hLR hRN
  · intro d hd
    exact (sieve_jointSmallCoefficients_support e _ y _ hd).1
  · intro d hd
    exact (sieve_jointSmallCoefficients_support e _ y _ hd).2.1.trans
      (Real.rpow_le_rpow_of_exponent_le (one_lt_of_quarter_le hN).le (by norm_num [δ]))
  · intro d _
    exact abs_sieve_jointSmallCoefficients_le_one e _ y N _ d
  · intro d hd
    exact (sieve_jointSmallCoefficients_support e _ y _ hd).2.2.1

theorem sieve_smallJoint_log_sandwich_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (y : ℕ)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) :
    let U := preSieveCutoff sieveDimension
    let lam := jointSmallCoefficients e (preSieveModulus U A.modulus) y KernelData.kernelH δ (δ ^ 2) N
      KernelData.kernelH_pos (by norm_num [δ]) (one_lt_of_quarter_le hN)
    let S := A.singlePrimeMoment (Finset.Ioc L R)
      (fun r ↦ if r ≡ 0 [MOD preSieveModulus U A.modulus] then A.maynardWeight lam r else 0) (e (.inl 0))
    Real.log N * S ≤ logPrimeMoment A U L R lam (e (.inl 0)) ∧
      logPrimeMoment A U L R lam (e (.inl 0)) ≤ (1 + 1 / 100000000 : ℝ) * Real.log N * S :=
  logPrimeMoment_sandwich A _ L R _ (e (.inl 0)) _ _ (Single.sieve_primeForm_log_bounds_M0 A hD hN L R hNL hRN (e (.inl 0)))

end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
