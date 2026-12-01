import Erdos287.ZeroMomentMellin.MainTerm
import Mathlib.Data.Nat.Totient
import Erdos287.KernelIntegrals.LowerBounds

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients KernelIntegrals EulerFactors

def frozenPrimeProductR (U D : ℕ) : ℝ := ∏ p ∈ preSievePrimes U D, (1 - 1 / (p : ℝ))

theorem frozenPrimeProductR_ofReal (U D : ℕ) :
    (frozenPrimeProductR U D : ℂ) = frozenPrimeProduct U D := by
  unfold frozenPrimeProductR frozenPrimeProduct
  push_cast
  rfl

theorem frozenPrimeProductR_pos (U D : ℕ) : 0 < frozenPrimeProductR U D := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_preSievePrimes hp).two_le
  have h : (1 : ℝ) / p < 1 := (div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)
  linarith

theorem frozenPrimeProductR_le_one (U D : ℕ) : frozenPrimeProductR U D ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_preSievePrimes hp).two_le
    have h : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)
    linarith
  · intro p _
    have h : 0 ≤ (1 : ℝ) / p := by positivity
    linarith

theorem frozenPrimeProductR_totient (U D : ℕ) :
    frozenPrimeProductR U D = (Nat.totient (preSieveModulus U D) : ℝ) / preSieveModulus U D := by
  let W := preSieveModulus U D
  have hW : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (preSieveModulus_pos U D).ne'
  have hfac : W.primeFactors = preSievePrimes U D :=
    Nat.primeFactors_prod (fun _ hp ↦ prime_of_mem_preSievePrimes hp)
  have hφ : (Nat.totient W : ℝ) = (W : ℝ) * ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have ht := congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors W)
    push_cast at ht
    exact ht
  rw [hfac] at hφ
  change frozenPrimeProductR U D = (Nat.totient W : ℝ) / W
  rw [hφ]
  unfold frozenPrimeProductR
  simp only [one_div]
  exact (mul_div_cancel_left₀ _ hW).symm

def zeroMomentNormalizationR (k U D : ℕ) (N : ℝ) : ℝ :=
  (preSieveModulus U D : ℝ) * (frozenPrimeProductR U D * Real.log N) ^ k

theorem zeroMomentNormalizationR_eq_totient (k U D : ℕ) (N : ℝ) :
    zeroMomentNormalizationR k U D N = (preSieveModulus U D : ℝ) *
      (((Nat.totient (preSieveModulus U D) : ℝ) / preSieveModulus U D) * Real.log N) ^ k := by
  rw [zeroMomentNormalizationR, frozenPrimeProductR_totient]

theorem zeroMomentNormalizationR_ofReal (k U D : ℕ) (N : ℝ) :
    (zeroMomentNormalizationR k U D N : ℂ) = zeroMomentNormalization k U D N := by
  unfold zeroMomentNormalizationR zeroMomentNormalization
  push_cast
  rw [frozenPrimeProductR_ofReal, mul_pow]
  ring

theorem zeroMomentNormalizationR_pos (k U D : ℕ) {N : ℝ} (hN : 1 < N) :
    0 < zeroMomentNormalizationR k U D N := by
  exact mul_pos (by exact_mod_cast preSieveModulus_pos U D)
    (pow_pos (mul_pos (frozenPrimeProductR_pos U D) (Real.log_pos hN)) _)

theorem zeroMomentNormalizationR_le (k U D : ℕ) {N : ℝ} (hN : 1 < N) :
    zeroMomentNormalizationR k U D N ≤ (preSieveModulus U D : ℝ) * (Real.log N) ^ k := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg (frozenPrimeProductR_pos U D).le (Real.log_pos hN).le)
    (mul_le_of_le_one_left (Real.log_pos hN).le (frozenPrimeProductR_le_one U D)) _

private theorem fixed_log_coefficient (k : ℕ) (hk : 26 ≤ k) : 4 * k + 1 ≤ 2 ^ (k ^ 8 + 4) := by
  have hp : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk8 : k ≤ k ^ 8 := Nat.le_self_pow (by decide) k
  calc
    4 * k + 1 ≤ 16 * 2 ^ k := by omega
    _ = 2 ^ (k + 4) := by rw [pow_add]; norm_num; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem fixed_scale_log_bound (k D W : ℕ) (hk : 26 ≤ k) (hD : 0 < D) (hW : 0 < W) :
    Real.log ((1000000000 : ℝ) * W * (k : ℝ) ^ (4 * k)) ≤
      (2 : ℝ) ^ (k ^ 8 + 4) * Real.log ((10 : ℝ) ^ 100 * D * W * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hlnk := Real.log_natCast_nonneg k
  have hlnD := Real.log_natCast_nonneg D
  have hlnW := Real.log_natCast_nonneg W
  have hln10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  let C := Real.log ((10 : ℝ) ^ 100 * D * W * k)
  have hC : C = 100 * Real.log 10 + Real.log D + Real.log W + Real.log k := by
    dsimp [C]
    rw [Real.log_mul (by positivity) hk0.ne', Real.log_mul (by positivity) hW0.ne',
      Real.log_mul (by positivity) hD0.ne', Real.log_pow]
    norm_num
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hC1 : 9 * Real.log 10 + Real.log W ≤ C := by rw [hC]; linarith
  have hCk : Real.log k ≤ C := by rw [hC]; linarith
  have hcoef : 4 * (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k ^ 8 + 4) := by exact_mod_cast fixed_log_coefficient k hk
  calc
    _ = 9 * Real.log 10 + Real.log W + (4 * (k : ℝ)) * Real.log k := by
      rw [Real.log_mul (by positivity) (pow_ne_zero _ hk0.ne'), Real.log_mul (by norm_num) hW0.ne', Real.log_pow]
      rw [show (1000000000 : ℝ) = 10 ^ 9 by norm_num, Real.log_pow]
      push_cast
      ring
    _ ≤ (4 * (k : ℝ) + 1) * C := by
      have hm := mul_le_mul_of_nonneg_left hCk (by positivity : 0 ≤ 4 * (k : ℝ))
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hC0

private theorem root_le_log_div {v : ℝ} (hv : (1000 : ℝ) ^ 2 ≤ v) :
    v ^ (1 / 1000 : ℝ) ≤ v / 1000 := by
  have hv1 : 1 ≤ v := by nlinarith
  have hroot : 1000 ≤ Real.sqrt v := by
    have h := Real.sqrt_le_sqrt hv
    norm_num at h
    exact h
  calc
    _ ≤ Real.sqrt v := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
    _ ≤ _ := by
      nlinarith [Real.sq_sqrt (show 0 ≤ v by linarith),
        mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr hroot)]

attribute [local irreducible] sieveDimension M26

theorem sieve_zeroMomentMain_real_error_M26 (A : IntegerTemplate sieveDimension)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    |zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N *
      A.zeroMomentMain (preSieveCutoff sieveDimension) (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) - sieveSmoothI| ≤
      (1 / 10000000000 : ℝ) * sieveSmoothI := by
  have he := sieve_zeroMomentMain_error_M26 A hDbound hN
  rw [← zeroMomentNormalizationR_ofReal] at he
  have hc : (((zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N *
      A.zeroMomentMain (preSieveCutoff sieveDimension) (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) - sieveSmoothI : ℝ) : ℂ)) =
      (zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N : ℂ) *
        (A.zeroMomentMain (preSieveCutoff sieveDimension) (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) : ℂ) - sieveSmoothI := by
    push_cast
    rfl
  rw [← hc, Complex.norm_real, Real.norm_eq_abs] at he
  apply he.trans
  calc
    _ = (1 / 10000000000 : ℝ) * (1 / (sieveDimension : ℝ) ^ (4 * sieveDimension)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sieveSmoothI_lower_bound (by norm_num)

theorem sieve_zeroMoment_fixed_loss_M26 (A : IntegerTemplate sieveDimension)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (1000000000 : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) * (Real.log N) ^ sieveDimension ≤ N ^ (1 / 500 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := one_le_log_of_M26_quarter_le hN
  have hv20 : (1000 : ℝ) ^ 2 ≤ Real.log N := by
    have ht := two_pow_le_log_of_M26_quarter_le (e := 20)
      (by have := threshold_exponent_ge_1024; omega) hN
    exact (by norm_num : (1000 : ℝ) ^ 2 ≤ 2 ^ 20).trans ht
  have hcommon := common_scale_bound hN (log_preSieve_budget sieveDimension_ge_26 A.modulus_pos hDbound)
  have hlog := fixed_scale_log_bound sieveDimension A.modulus
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) sieveDimension_ge_26 A.modulus_pos
    (preSieveModulus_pos _ _)
  have hlog2 : 0 ≤ Real.log (2 + Real.log N) := Real.log_nonneg (by linarith)
  have hfixed : (1000000000 : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ N ^ (1 / 1000 : ℝ) := by
    apply Real.le_rpow_of_log_le hN0
    calc
      _ ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) *
          Real.log ((10 : ℝ) ^ 100 * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension) := hlog
      _ ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) *
          (Real.log ((10 : ℝ) ^ 100 * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension) +
            Real.log (2 + Real.log N)) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlog2) (by positivity)
      _ ≤ (Real.log N) ^ (1 / 1000 : ℝ) := hcommon
      _ ≤ Real.log N / 1000 := root_le_log_div hv20
      _ = (1 / 1000 : ℝ) * Real.log N := by ring
  have hvariable : (Real.log N) ^ sieveDimension ≤ N ^ (1 / 1000 : ℝ) := by
    calc
      _ ≤ (1 + Real.log N) ^ sieveDimension := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ (1 + Real.log N) ^ (2 * (sieveDimension - 1)) :=
        pow_le_pow_right₀ (by linarith) (by have := sieveDimension_ge_26; omega)
      _ ≤ _ := zeroMoment_logarithmic_loss hN
  calc
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ) := mul_le_mul hfixed hvariable (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; norm_num

def zeroMomentReference (A : IntegerTemplate sieveDimension) (N : ℝ) (L R : ℕ) : ℝ :=
  ((R : ℝ) - L) * sieveSmoothI /
    zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N

theorem sieve_rounding_le_reference_M26 (A : IntegerTemplate sieveDimension)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    N ^ (1 / 100 : ℝ) ≤ (1 / 1000000 : ℝ) * zeroMomentReference A N L R := by
  have hN1 := one_lt_of_M26_quarter_le hN
  have hN0 := pos_of_M26_quarter_le hN
  have hden := zeroMomentNormalizationR_pos sieveDimension (preSieveCutoff sieveDimension) A.modulus hN1
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hmass : 1 ≤ (sieveDimension : ℝ) ^ (4 * sieveDimension) * sieveSmoothI := by
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hk0 _)).mp sieveSmoothI_lower_bound
  have hfixed := sieve_zeroMoment_fixed_loss_M26 A hDbound hN
  have hpow : N ^ (1 / 100 : ℝ) * N ^ (1 / 500 : ℝ) ≤ N := by
    rw [← Real.rpow_add hN0]
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)).trans_eq (Real.rpow_one N)
  have hpay : N ^ (1 / 100 : ℝ) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * (Real.log N) ^ sieveDimension) *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ N / 1000000000 := by
    have hm := mul_le_mul_of_nonneg_left hfixed (Real.rpow_nonneg hN0.le (1 / 100 : ℝ))
    nlinarith
  have hpayNorm : N ^ (1 / 100 : ℝ) *
      zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ (1 / 1000000 : ℝ) * ((R : ℝ) - L) := by
    have hm := mul_le_mul_of_nonneg_left (zeroMomentNormalizationR_le sieveDimension (preSieveCutoff sieveDimension) A.modulus hN1)
      (by positivity : 0 ≤ N ^ (1 / 100 : ℝ))
    have hm' := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (sieveDimension : ℝ) ^ (4 * sieveDimension))
    nlinarith
  have hpaid : N ^ (1 / 100 : ℝ) *
      zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N ≤
        (1 / 1000000 : ℝ) * ((R : ℝ) - L) * sieveSmoothI := by
    calc
      _ ≤ (N ^ (1 / 100 : ℝ) * zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N) *
          ((sieveDimension : ℝ) ^ (4 * sieveDimension) * sieveSmoothI) :=
        le_mul_of_one_le_right (by positivity) hmass
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_right hpayNorm sieveSmoothI_pos.le
        nlinarith
  calc
    _ ≤ ((1 / 1000000 : ℝ) * ((R : ℝ) - L) * sieveSmoothI) /
        zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N := (le_div_iff₀ hden).mpr hpaid
    _ = _ := by unfold zeroMomentReference; ring

def zeroMomentSum (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc L R,
    if n ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] then
      A.maynardWeight (sieveCoefficients N hN) n else 0

theorem zeroMomentReference_pos (A : IntegerTemplate sieveDimension) {N : ℝ} (hN : 1 < N)
    (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L) : 0 < zeroMomentReference A N L R := by
  apply div_pos (mul_pos (by linarith) sieveSmoothI_pos)
  exact zeroMomentNormalizationR_pos _ _ _ hN

theorem sieve_zeroMoment_relative_error_M26 (A : IntegerTemplate sieveDimension)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    |zeroMomentSum A N (one_lt_of_M26_quarter_le hN) L R - zeroMomentReference A N L R| ≤
      (1 / 100000 : ℝ) * zeroMomentReference A N L R := by
  let U := preSieveCutoff sieveDimension
  let norm := zeroMomentNormalizationR sieveDimension U A.modulus N
  let X := (R : ℝ) - L
  let main := A.zeroMomentMain U (sieveCoefficients N (one_lt_of_M26_quarter_le hN))
  let Z := zeroMomentReference A N L R
  have hN1 := one_lt_of_M26_quarter_le hN
  have hnorm : 0 < norm := zeroMomentNormalizationR_pos _ _ _ hN1
  have hX : 0 < X := by dsimp [X]; linarith
  have hZ : 0 < Z := zeroMomentReference_pos A hN1 L R hwindow
  have hLR : L ≤ R := by exact_mod_cast (show (L : ℝ) ≤ R by dsimp [X] at hX; linarith)
  have hround : |zeroMomentSum A N hN1 L R - X * main| ≤ (1 / 1000000 : ℝ) * Z :=
    (sieve_zeroMoment_rounding_M26 A hN L R hLR).trans (sieve_rounding_le_reference_M26 A hDbound hN L R hwindow)
  have hmain : |X * main - Z| ≤ (1 / 10000000000 : ℝ) * Z := by
    have he := sieve_zeroMomentMain_real_error_M26 A hDbound hN
    have hEq : X * main - Z = (X / norm) * (norm * main - sieveSmoothI) := by
      change X * main - X * sieveSmoothI / norm = (X / norm) * (norm * main - sieveSmoothI)
      field_simp [hnorm.ne']
    rw [hEq, abs_mul, abs_of_nonneg (div_nonneg hX.le hnorm.le)]
    calc
      _ ≤ (X / norm) * ((1 / 10000000000 : ℝ) * sieveSmoothI) :=
        mul_le_mul_of_nonneg_left he (div_nonneg hX.le hnorm.le)
      _ = _ := by dsimp [Z, zeroMomentReference, norm, X]; ring
  have htri : |zeroMomentSum A N hN1 L R - Z| ≤
      |zeroMomentSum A N hN1 L R - X * main| + |X * main - Z| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (zeroMomentSum A N hN1 L R - X * main) (X * main - Z)
  exact (htri.trans (add_le_add hround hmain)).trans (by nlinarith)

theorem sieve_zeroMoment_bounds_M26 (A : IntegerTemplate sieveDimension)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    0 < zeroMomentReference A N L R ∧
      (1 - (1 / 100000 : ℝ)) * zeroMomentReference A N L R ≤
        zeroMomentSum A N (one_lt_of_M26_quarter_le hN) L R ∧
      zeroMomentSum A N (one_lt_of_M26_quarter_le hN) L R ≤
        (1 + (1 / 100000 : ℝ)) * zeroMomentReference A N L R := by
  have hp := zeroMomentReference_pos A (one_lt_of_M26_quarter_le hN) L R hwindow
  have he := abs_le.mp (sieve_zeroMoment_relative_error_M26 A hDbound hN L R hwindow)
  refine ⟨hp, ?_, ?_⟩ <;> linarith

theorem sieve_zeroMomentSum_pos_M26 (A : IntegerTemplate sieveDimension)
    (hDbound : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    0 < zeroMomentSum A N (one_lt_of_M26_quarter_le hN) L R := by
  obtain ⟨hp, hlo, _⟩ := sieve_zeroMoment_bounds_M26 A hDbound hN L R hwindow
  exact (mul_pos (by norm_num : (0 : ℝ) < 1 - 1 / 100000) hp).trans_le hlo

end

end Erdos287.ZeroMomentMellin
