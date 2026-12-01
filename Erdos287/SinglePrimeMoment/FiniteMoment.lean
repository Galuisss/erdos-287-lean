import Erdos287.SinglePrimeMoment.MainTerm
import Erdos287.SinglePrimeMoment.LogWeight

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients KernelIntegrals ZeroMomentMellin

/-- The one-prime logarithmic main term uses the zero-prime normalization divided by `log N`. -/
def singlePrimeNormalizationR (k U D : ℕ) (N : ℝ) : ℝ :=
  zeroMomentNormalizationR k U D N / Real.log N

theorem singlePrimeNormalizationR_ofReal {k : ℕ} (hk : 1 ≤ k) (U D : ℕ) {N : ℝ} (hN : 1 < N) :
    (singlePrimeNormalizationR k U D N : ℂ) = singlePrimeNormalization k U D N := by
  rw [singlePrimeNormalizationR, Complex.ofReal_div, zeroMomentNormalizationR_ofReal]
  exact ((eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.log_pos hN).ne')).mpr
    (singlePrimeNormalization_mul_log hk U D N)).symm

theorem singlePrimeNormalizationR_pos (k U D : ℕ) {N : ℝ} (hN : 1 < N) :
    0 < singlePrimeNormalizationR k U D N :=
  div_pos (zeroMomentNormalizationR_pos k U D hN) (Real.log_pos hN)

attribute [local irreducible] sieveDimension M26

theorem sieveSmoothJ_pos : 0 < sieveSmoothJ := by
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  exact (by positivity : 0 < 1 / (sieveDimension : ℝ) ^ (4 * sieveDimension)).trans_le sieveSmoothJ_lower_bound

theorem sieve_singlePrimeMain_real_error_M26 (A : IntegerTemplate sieveDimension) (i : Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    |singlePrimeNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N *
      singlePrimeMain A (preSieveCutoff sieveDimension) (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) i - sieveSmoothJ| ≤
      (1 / 10000000000 : ℝ) * sieveSmoothJ := by
  have he := sieve_singlePrimeMain_error_M26 A i hD hN
  rw [← singlePrimeNormalizationR_ofReal (by have := sieveDimension_ge_26; omega)
    (preSieveCutoff sieveDimension) A.modulus (one_lt_of_M26_quarter_le hN)] at he
  have hc : (((singlePrimeNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N *
      singlePrimeMain A (preSieveCutoff sieveDimension) (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) i - sieveSmoothJ : ℝ) : ℂ)) =
      (singlePrimeNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N : ℂ) *
        (singlePrimeMain A (preSieveCutoff sieveDimension) (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) i : ℂ) - sieveSmoothJ := by
    push_cast
    rfl
  rw [← hc, Complex.norm_real, Real.norm_eq_abs] at he
  apply he.trans
  calc
    _ = (1 / 10000000000 : ℝ) * (1 / (sieveDimension : ℝ) ^ (4 * sieveDimension)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sieveSmoothJ_lower_bound (by norm_num)

theorem sieve_prime_rounding_normalized_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    N ^ (98 / 100 : ℝ) * zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N ≤
      (1 / 1000000 : ℝ) * ((R : ℝ) - L) * sieveSmoothJ := by
  have hN1 := one_lt_of_M26_quarter_le hN
  have hN0 := pos_of_M26_quarter_le hN
  have hnorm := zeroMomentNormalizationR_pos sieveDimension (preSieveCutoff sieveDimension) A.modulus hN1
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hmass : 1 ≤ (sieveDimension : ℝ) ^ (4 * sieveDimension) * sieveSmoothJ := by
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hk0 _)).mp sieveSmoothJ_lower_bound
  have hfixed := sieve_zeroMoment_fixed_loss_M26 A hD hN
  have hpow : N ^ (98 / 100 : ℝ) * N ^ (1 / 500 : ℝ) ≤ N := by
    rw [← Real.rpow_add hN0]
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)).trans_eq (Real.rpow_one N)
  have hpay : N ^ (98 / 100 : ℝ) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * (Real.log N) ^ sieveDimension) *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ N / 1000000000 := by
    have hm := mul_le_mul_of_nonneg_left hfixed (Real.rpow_nonneg hN0.le (98 / 100 : ℝ))
    nlinarith
  have hpayNorm : N ^ (98 / 100 : ℝ) *
      zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ (1 / 1000000 : ℝ) * ((R : ℝ) - L) := by
    have hm := mul_le_mul_of_nonneg_left (zeroMomentNormalizationR_le sieveDimension (preSieveCutoff sieveDimension) A.modulus hN1)
      (by positivity : 0 ≤ N ^ (98 / 100 : ℝ))
    have hm' := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (sieveDimension : ℝ) ^ (4 * sieveDimension))
    nlinarith
  calc
    _ ≤ (N ^ (98 / 100 : ℝ) * zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N) *
        ((sieveDimension : ℝ) ^ (4 * sieveDimension) * sieveSmoothJ) := le_mul_of_one_le_right (by positivity) hmass
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right hpayNorm sieveSmoothJ_pos.le
      nlinarith

theorem sieve_logPrimeMoment_normalized_error_M26 (A : IntegerTemplate sieveDimension) (i : Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    |singlePrimeNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N *
      logPrimeMoment A (preSieveCutoff sieveDimension) L R (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) i -
        ((R : ℝ) - L) * sieveSmoothJ| ≤ (2 / 1000000 : ℝ) * ((R : ℝ) - L) * sieveSmoothJ := by
  let a := singlePrimeNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N
  let X := (R : ℝ) - L
  let H := logPrimeMoment A (preSieveCutoff sieveDimension) L R (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) i
  let M := singlePrimeMain A (preSieveCutoff sieveDimension) (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) i
  have hN1 := one_lt_of_M26_quarter_le hN
  have ha : 0 < a := singlePrimeNormalizationR_pos _ _ _ hN1
  have hX : 0 < X := by dsimp [X]; linarith [pos_of_M26_quarter_le hN]
  have hLR : L ≤ R := by exact_mod_cast (show (L : ℝ) ≤ R by dsimp [X] at hX; linarith)
  have hround : |H - X * M| ≤ N ^ (98 / 100 : ℝ) := sieve_logPrimeMoment_error_M26 A hD hN L R hNL hLR hRN i
  have hmain : |a * M - sieveSmoothJ| ≤ (1 / 10000000000 : ℝ) * sieveSmoothJ := sieve_singlePrimeMain_real_error_M26 A i hD hN
  have hale : a ≤ zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N :=
    div_le_self (zeroMomentNormalizationR_pos _ _ _ hN1).le (one_le_log_of_M26_quarter_le hN)
  have hpay : a * N ^ (98 / 100 : ℝ) ≤ (1 / 1000000 : ℝ) * X * sieveSmoothJ := by
    apply le_trans _ (sieve_prime_rounding_normalized_M26 A hD hN L R hwindow)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hale (by positivity : 0 ≤ N ^ (98 / 100 : ℝ))
  calc
    _ = |a * (H - X * M) + X * (a * M - sieveSmoothJ)| := by congr 1; dsimp [a, X, H, M]; ring
    _ ≤ |a * (H - X * M)| + |X * (a * M - sieveSmoothJ)| := abs_add_le _ _
    _ = a * |H - X * M| + X * |a * M - sieveSmoothJ| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hX]
    _ ≤ a * N ^ (98 / 100 : ℝ) + X * ((1 / 10000000000 : ℝ) * sieveSmoothJ) :=
      add_le_add (mul_le_mul_of_nonneg_left hround ha.le) (mul_le_mul_of_nonneg_left hmain hX.le)
    _ ≤ _ := by nlinarith [mul_pos hX sieveSmoothJ_pos]

def singlePrimeReference (A : IntegerTemplate sieveDimension) (N : ℝ) (L R : ℕ) : ℝ :=
  ((R : ℝ) - L) * sieveSmoothJ / zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N

def singlePrimeSum (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ)
    (i : Fin sieveDimension) : ℝ :=
  A.singlePrimeMoment (Finset.Ioc L R)
    (fun n ↦ if n ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] then
      A.maynardWeight (sieveCoefficients N hN) n else 0) i

/-- The actual finite first prime moment, with the same normalization as the zero-prime moment. -/
theorem sieve_singlePrime_bounds_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) (i : Fin sieveDimension) :
    0 < singlePrimeReference A N L R ∧
      (1 - (1 / 100000 : ℝ)) * singlePrimeReference A N L R ≤
        singlePrimeSum A N (one_lt_of_M26_quarter_le hN) L R i ∧
      singlePrimeSum A N (one_lt_of_M26_quarter_le hN) L R i ≤
        (1 + (1 / 100000 : ℝ)) * singlePrimeReference A N L R := by
  let norm := zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N
  let X := (R : ℝ) - L
  let S := singlePrimeSum A N (one_lt_of_M26_quarter_le hN) L R i
  let H := logPrimeMoment A (preSieveCutoff sieveDimension) L R (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) i
  let a := singlePrimeNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N
  let Z := singlePrimeReference A N L R
  have hN1 := one_lt_of_M26_quarter_le hN
  have hnorm : 0 < norm := zeroMomentNormalizationR_pos _ _ _ hN1
  have ha : 0 < a := singlePrimeNormalizationR_pos _ _ _ hN1
  have hX : 0 < X := by dsimp [X]; linarith [pos_of_M26_quarter_le hN]
  have hZ : 0 < Z := div_pos (mul_pos hX sieveSmoothJ_pos) hnorm
  have heq : norm * Z = X * sieveSmoothJ := by
    change norm * (X * sieveSmoothJ / norm) = _
    field_simp [hnorm.ne']
  have haven : a * Real.log N = norm := by
    change (norm / Real.log N) * Real.log N = norm
    exact div_mul_cancel₀ norm (Real.log_pos hN1).ne'
  have herr := abs_le.mp (sieve_logPrimeMoment_normalized_error_M26 A i hD hN L R hNL hRN hwindow)
  change -((2 / 1000000 : ℝ) * X * sieveSmoothJ) ≤ a * H - X * sieveSmoothJ ∧
    a * H - X * sieveSmoothJ ≤ (2 / 1000000 : ℝ) * X * sieveSmoothJ at herr
  have hlogs := sieve_logPrimeMoment_sandwich_M26 A hD hN L R hNL hRN i
  change Real.log N * S ≤ H ∧ H ≤ (1 + 1 / 100000000 : ℝ) * Real.log N * S at hlogs
  have hscale := congrArg (fun x : ℝ ↦ x * S) haven
  have hl : norm * S ≤ a * H := by
    have ht := mul_le_mul_of_nonneg_left hlogs.1 ha.le
    nlinarith only [ht, hscale]
  have hu : a * H ≤ (1 + 1 / 100000000 : ℝ) * norm * S := by
    have ht := mul_le_mul_of_nonneg_left hlogs.2 ha.le
    nlinarith only [ht, hscale]
  refine ⟨hZ, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hnorm).mp
    nlinarith [mul_pos hX sieveSmoothJ_pos]
  · apply (mul_le_mul_iff_right₀ hnorm).mp
    nlinarith [mul_pos hX sieveSmoothJ_pos]

theorem sieve_singlePrimeSum_pos_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) (i : Fin sieveDimension) :
    0 < singlePrimeSum A N (one_lt_of_M26_quarter_le hN) L R i := by
  obtain ⟨hZ, hlow, _⟩ := sieve_singlePrime_bounds_M26 A hD hN L R hNL hRN hwindow i
  exact (mul_pos (by norm_num : (0 : ℝ) < 1 - 1 / 100000) hZ).trans_le hlow

end

end Erdos287.SinglePrimeMoment
