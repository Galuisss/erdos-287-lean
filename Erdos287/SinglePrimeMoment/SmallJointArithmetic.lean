import Erdos287.SinglePrimeMoment.SmallJoint
import Erdos287.SinglePrimeMoment.LogWeight

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients MaynardSieve

/-- A complete finite prime progression estimate when the prime coordinate is already marked. -/
theorem logPrimeMoment_error_of_marked_support {k : ℕ} (A : IntegerTemplate k) (U L R : ℕ)
    (lam : (Fin k → ℕ) →₀ ℝ) (i : Fin k) (hLR : L ≤ R)
    (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j) (hmarked : ∀ d ∈ lam.support, d i = 1)
    (hL : Real.exp 128 ≤ (A.primeForm i L : ℝ))
    (hQ : ∀ d ∈ lam.support, ∀ f ∈ lam.support, primeModulus A U i d f ≤ A.primeForm i L) :
    |logPrimeMoment A U L R lam i - ((R : ℝ) - L) * singlePrimeMain A U lam i| ≤
      (primeProgressionError (A.primeForm i L) + primeProgressionError (A.primeForm i R)) *
        (∑ d ∈ lam.support, |lam d|) ^ 2 := by
  classical
  have hmarkedSupport : markedSupport lam i = lam.support := Finset.filter_eq_self.mpr hmarked
  have hexp : logPrimeMoment A U L R lam i = ∑ d ∈ lam.support, ∑ f ∈ lam.support,
      lam d * lam f * pairSum A.primeSlopes (Finset.Ioc L R)
        (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus]) (primeTest A i (fun p ↦ Real.log p)) d f := by
    rw [← sum_squareWeight A.primeSlopes lam (Finset.Ioc L R)
      (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus]) (primeTest A i (fun p ↦ Real.log p))]
    unfold logPrimeMoment
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ≡ 0 [MOD preSieveModulus U A.modulus] <;>
      simp [IntegerTemplate.maynardWeight, hn, mul_comm]
  have hid : logPrimeMoment A U L R lam i - ((R : ℝ) - L) * singlePrimeMain A U lam i =
      ∑ d ∈ lam.support, ∑ f ∈ lam.support, lam d * lam f *
        (pairSum A.primeSlopes (Finset.Ioc L R) (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus])
          (primeTest A i (fun p ↦ Real.log p)) d f - ((R : ℝ) - L) * primePairDensity A U d f) := by
    rw [hexp]
    unfold singlePrimeMain
    rw [hmarkedSupport]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro f _
    ring
  rw [hid]
  exact weighted_double_error_le lam.support lam _ (fun d hd f hf ↦
    pairLogPrimeSum_error A U i d f L R hLR (hpos d hd) (hpos f hf) (hmarked d hd) (hmarked f hf) hL (hQ d hd f hf))

attribute [local irreducible] sieveDimension M26

theorem coefficient_mass_sq_of_small_support {k : ℕ} (hk : 0 < k) {N : ℝ} (hN1 : 1 < N)
    (lam : (Fin k → ℕ) →₀ ℝ) (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j)
    (hsupport : ∀ d ∈ lam.support, ((∏ j, d j : ℕ) : ℝ) ≤ N ^ (1 / 1000 : ℝ))
    (hcoeff : ∀ d ∈ lam.support, |lam d| ≤ 1)
    (hlogloss : (1 + Real.log N) ^ (2 * (k - 1)) ≤ N ^ (1 / 1000 : ℝ)) :
    (∑ d ∈ lam.support, |lam d|) ^ 2 ≤ N ^ (3 / 1000 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hv := Real.log_nonneg hN1.le
  have htuple : lam.support ⊆ @Nat.finMulAntidiagLE (Fin k) (Fin.fintype k) (instDecidableEqFin k) ⌊N ^ (1 / 1000 : ℝ)⌋₊ := by
    intro d hd
    exact (@Nat.mem_finMulAntidiagLE_iff (Fin k) (Fin.fintype k) (instDecidableEqFin k)
      ⌊N ^ (1 / 1000 : ℝ)⌋₊ d).mpr ⟨Nat.le_floor (hsupport d hd), fun j ↦ (hpos d hd j).ne'⟩
  have hl1 := finsupp_tuple_l1_bound_pos hk ⌊N ^ (1 / 1000 : ℝ)⌋₊ lam htuple hcoeff
  have hfloor : (⌊N ^ (1 / 1000 : ℝ)⌋₊ : ℝ) ≤ N ^ (1 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hpowone : 1 ≤ N ^ (1 / 1000 : ℝ) := Real.one_le_rpow hN1.le (by norm_num)
  have hfloorone : 1 ≤ ⌊N ^ (1 / 1000 : ℝ)⌋₊ := Nat.le_floor (by simpa using hpowone)
  have hfloorpos : (0 : ℝ) < ⌊N ^ (1 / 1000 : ℝ)⌋₊ := by exact_mod_cast hfloorone
  have hlog : Real.log ⌊N ^ (1 / 1000 : ℝ)⌋₊ ≤ Real.log N := by
    have ht := Real.log_le_log hfloorpos hfloor
    rw [Real.log_rpow hN0] at ht
    exact ht.trans (by linarith)
  have hmass : 0 ≤ ∑ d ∈ lam.support, |lam d| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc
    _ ≤ ((⌊N ^ (1 / 1000 : ℝ)⌋₊ : ℝ) * (1 + Real.log ⌊N ^ (1 / 1000 : ℝ)⌋₊) ^ (k - 1)) ^ 2 := pow_le_pow_left₀ hmass hl1 2
    _ = (⌊N ^ (1 / 1000 : ℝ)⌋₊ : ℝ) ^ 2 * (1 + Real.log ⌊N ^ (1 / 1000 : ℝ)⌋₊) ^ (2 * (k - 1)) := by
      rw [mul_pow, ← pow_mul]; congr 2; omega
    _ ≤ (N ^ (1 / 1000 : ℝ)) ^ 2 * (1 + Real.log N) ^ (2 * (k - 1)) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2)
        (pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊N ^ (1 / 1000 : ℝ)⌋₊ by
          exact_mod_cast hfloorone); linarith) (by linarith) _) (by positivity) (by positivity)
    _ ≤ (N ^ (1 / 1000 : ℝ)) ^ 2 * N ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogloss (by positivity)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]; norm_num

theorem coefficient_mass_sq_of_small_support_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (lam : (Fin sieveDimension → ℕ) →₀ ℝ)
    (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j)
    (hsupport : ∀ d ∈ lam.support, ((∏ j, d j : ℕ) : ℝ) ≤ N ^ (1 / 1000 : ℝ))
    (hcoeff : ∀ d ∈ lam.support, |lam d| ≤ 1) :
    (∑ d ∈ lam.support, |lam d|) ^ 2 ≤ N ^ (3 / 1000 : ℝ) :=
  coefficient_mass_sq_of_small_support sieveDimension_pos (one_lt_of_M26_quarter_le hN) lam hpos hsupport hcoeff
    (zeroMoment_logarithmic_loss hN)

theorem logPrimeMoment_error_of_small_support_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (lam : (Fin sieveDimension → ℕ) →₀ ℝ) (i : Fin sieveDimension)
    (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j)
    (hsupport : ∀ d ∈ lam.support, ((∏ j, d j : ℕ) : ℝ) ≤ N ^ (1 / 1000 : ℝ))
    (hcoeff : ∀ d ∈ lam.support, |lam d| ≤ 1) (hmarked : ∀ d ∈ lam.support, d i = 1) :
    |logPrimeMoment A (preSieveCutoff sieveDimension) L R lam i -
      ((R : ℝ) - L) * singlePrimeMain A (preSieveCutoff sieveDimension) lam i| ≤ N ^ (98 / 100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le hN
  have hQ : ∀ d ∈ lam.support, ∀ f ∈ lam.support,
      primeModulus A (preSieveCutoff sieveDimension) i d f ≤ A.primeForm i L := by
    intro d hd f hf
    have hlcm := lcm_product_le_support_product d f (hpos d hd) (hpos f hf)
    have hW := (arithmetic_scales_M26 A hD hN).1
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
      have ht := two_pow_le_log_of_M26_quarter_le (e := 7) (by have := threshold_exponent_ge_1024; omega) hN
      norm_num at ht
      exact ht
    exact ((Real.le_log_iff_exp_le hN0).mp hv).trans
      (hNL.trans (by exact_mod_cast (primeForm_gt_variable A i L).le))
  have herr := logPrimeMoment_error_of_marked_support A (preSieveCutoff sieveDimension) L R lam i hLR hpos hmarked hL hQ
  have hLE : primeProgressionError (A.primeForm i L) ≤ N ^ (972 / 1000 : ℝ) :=
    primeProgressionError_endpoint_M26 A hD hN
      (by exact_mod_cast (show 1 ≤ A.primeForm i L by have := primeForm_gt_variable A i L; omega))
      (primeForm_endpoint_le_M26 A hD hN i L ((by exact_mod_cast hLR : (L : ℝ) ≤ R).trans hRN))
  have hRE : primeProgressionError (A.primeForm i R) ≤ N ^ (972 / 1000 : ℝ) :=
    primeProgressionError_endpoint_M26 A hD hN
      (by exact_mod_cast (show 1 ≤ A.primeForm i R by have := primeForm_gt_variable A i R; omega))
      (primeForm_endpoint_le_M26 A hD hN i R hRN)
  have htwo : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  have hE : primeProgressionError (A.primeForm i L) + primeProgressionError (A.primeForm i R) ≤ N ^ (973 / 1000 : ℝ) := by
    calc
      _ ≤ 2 * N ^ (972 / 1000 : ℝ) := by linarith
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (972 / 1000 : ℝ) := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  apply herr.trans
  calc
    _ ≤ N ^ (973 / 1000 : ℝ) * N ^ (3 / 1000 : ℝ) :=
      mul_le_mul hE (coefficient_mass_sq_of_small_support_M26 hN lam hpos hsupport hcoeff) (sq_nonneg _) (by positivity)
    _ = N ^ (976 / 1000 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)

theorem sieve_smallJoint_logPrimeMoment_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (y : ℕ)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N) :
    let U := preSieveCutoff sieveDimension
    let lam := jointSmallCoefficients e (preSieveModulus U A.modulus) y sieveKernelH sieveDelta (sieveDelta ^ 2) N
      sieveKernelH_pos (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN)
    |logPrimeMoment A U L R lam (e (.inl 0)) - ((R : ℝ) - L) * singlePrimeMain A U lam (e (.inl 0))| ≤
      N ^ (98 / 100 : ℝ) := by
  dsimp only
  apply logPrimeMoment_error_of_small_support_M26 A hD hN L R hNL hLR hRN
  · intro d hd
    exact (sieve_jointSmallCoefficients_support e _ y _ hd).1
  · intro d hd
    exact (sieve_jointSmallCoefficients_support e _ y _ hd).2.1.trans
      (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [sieveDelta]))
  · intro d _
    exact abs_sieve_jointSmallCoefficients_le_one e _ y N _ d
  · intro d hd
    exact (sieve_jointSmallCoefficients_support e _ y _ hd).2.2.1

theorem sieve_smallJoint_log_sandwich_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (y : ℕ)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N) :
    let U := preSieveCutoff sieveDimension
    let lam := jointSmallCoefficients e (preSieveModulus U A.modulus) y sieveKernelH sieveDelta (sieveDelta ^ 2) N
      sieveKernelH_pos (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN)
    let S := A.singlePrimeMoment (Finset.Ioc L R)
      (fun r ↦ if r ≡ 0 [MOD preSieveModulus U A.modulus] then A.maynardWeight lam r else 0) (e (.inl 0))
    Real.log N * S ≤ logPrimeMoment A U L R lam (e (.inl 0)) ∧
      logPrimeMoment A U L R lam (e (.inl 0)) ≤ (1 + 1 / 100000000 : ℝ) * Real.log N * S :=
  logPrimeMoment_sandwich A _ L R _ (e (.inl 0)) _ _ (sieve_primeForm_log_bounds_M26 A hD hN L R hNL hRN (e (.inl 0)))

end

end Erdos287.SinglePrimeMoment
