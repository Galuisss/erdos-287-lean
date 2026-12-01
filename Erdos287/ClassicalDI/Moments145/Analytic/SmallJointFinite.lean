import Erdos287.SinglePrimeMoment.SmallJointFiniteMoment
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.SmallJointMainTerm
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.Arithmetic
import Erdos287.ClassicalDI.Moments145.Analytic.SingleFinite

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.SinglePrimeMoment ZeroMomentMellin
open Erdos287.ClassicalDI.Moments145.Analytic.Single

attribute [local irreducible] sieveDimension M0

theorem actual_smoothL_pos : 0 < KernelData.smoothL := by
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  exact (by positivity : 0 < 1 / (sieveDimension : ℝ) ^ (4 * sieveDimension)).trans_le
    KernelData.smoothL_lower_bound


theorem sieve_smallJointMain_real_error_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    let U := preSieveCutoff sieveDimension
    let lam := jointSmallCoefficients e (preSieveModulus U A.modulus) (rhoPrimeCutoff N)
      KernelData.kernelH δ (δ ^ 2) N KernelData.kernelH_pos (by norm_num [δ]) (one_lt_of_quarter_le hN)
    |smallJointNormalizationR n U A.modulus (rhoPrimeCutoff N) N * singlePrimeMain A U lam (e (.inl 0)) - KernelData.smoothL| ≤
      (1 / 10000000000 : ℝ) * KernelData.smoothL := by
  dsimp only
  have hn : 1 ≤ n := by have := twoMarked_retained_dimension e; have := Threshold.dimension_ge_26; omega
  have he := sieve_smallJointMain_error_M0 A e hn hD hN
  rw [← smallJointNormalizationR_ofReal] at he
  have hmodel : KernelData.Integrals.scaledSmoothMoment sieveDimension δ 2 n = KernelData.smoothL := by
    rw [twoMarked_retained_dimension e]
    rfl
  rw [hmodel, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he
  apply he.trans
  calc
    _ = (1 / 10000000000 : ℝ) * (1 / (sieveDimension : ℝ) ^ (4 * sieveDimension)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left KernelData.smoothL_lower_bound (by norm_num)

theorem smallJointNormalizationR_le_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    smallJointNormalizationR n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N ≤
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus : ℝ) * (Real.log N) ^ (sieveDimension + 5) := by
  let U := preSieveCutoff sieveDimension
  let W := preSieveModulus U A.modulus
  let v := Real.log N
  have hv : 16 ≤ v := by
    have ht := Threshold.two_pow_le_log_of_quarter_le (e := 4)
      (by have hp := pow_pos sieveDimension_pos 10; omega) hN
    norm_num at ht
    exact ht
  have hP : (Mertens.preSievedPrimeProduct (rhoPrimeCutoff N) W)⁻¹ ≤ v ^ 5 := by
    apply (smallPrimeProduct_inv_bound_M0 A hN).trans
    calc
      _ ≤ (2 * v) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 16 * v ^ 4 := by ring
      _ ≤ v * v ^ 4 := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = _ := by ring
  have hφ : ((W.totient : ℕ) : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
  have hf : frozenPrimeProductR U A.modulus ^ n ≤ 1 :=
    pow_le_one₀ (frozenPrimeProductR_pos U A.modulus).le (frozenPrimeProductR_le_one U A.modulus)
  have hfr : 0 ≤ frozenPrimeProductR U A.modulus := (frozenPrimeProductR_pos U A.modulus).le
  have hPr : 0 ≤ Mertens.preSievedPrimeProduct (rhoPrimeCutoff N) W := (preSievedPrimeProduct_pos _ _).le
  have hn := pow_le_pow_right₀ (show 1 ≤ v by linarith) (Single.retained_dimension_le e)
  unfold smallJointNormalizationR
  rw [div_eq_mul_inv]
  calc
    _ ≤ (W : ℝ) * 1 * v ^ sieveDimension * v ^ 5 := mul_le_mul
      (mul_le_mul (mul_le_mul hφ hf (by positivity) (by positivity)) hn (by positivity) (by positivity))
      hP (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem sieve_smallJoint_rounding_normalized_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    N ^ (98 / 100 : ℝ) * smallJointNormalizationR n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N ≤
      (1 / 1000000 : ℝ) * ((R : ℝ) - L) * KernelData.smoothL := by
  have hN1 := one_lt_of_quarter_le hN
  have hN0 := Threshold.pos_of_quarter_le hN
  have hnorm := smallJointNormalizationR_pos n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) hN1
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hmass : 1 ≤ (sieveDimension : ℝ) ^ (4 * sieveDimension) * KernelData.smoothL := by
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hk0 _)).mp KernelData.smoothL_lower_bound
  have hfixed := sieve_zeroMoment_fixed_loss_M0 A hD hN
  have hlog5 : (Real.log N) ^ 5 ≤ N ^ (1 / 1000 : ℝ) := by
    calc
      _ ≤ (1 + Real.log N) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ (1 + Real.log N) ^ (2 * (sieveDimension - 1)) :=
        pow_le_pow_right₀ (by linarith) (by have := Threshold.dimension_ge_26; omega)
      _ ≤ _ := zeroMoment_logarithmic_loss hN
  have hfixed5 : (1000000000 : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) * (Real.log N) ^ (sieveDimension + 5) ≤ N ^ (3 / 1000 : ℝ) := by
    have hm := mul_le_mul hfixed hlog5 (by positivity) (by positivity)
    rw [← Real.rpow_add hN0] at hm
    norm_num at hm
    rw [pow_add]
    convert hm using 1 <;> ring
  have hpow : N ^ (98 / 100 : ℝ) * N ^ (3 / 1000 : ℝ) ≤ N := by
    rw [← Real.rpow_add hN0]
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)).trans_eq (Real.rpow_one N)
  have hpay : N ^ (98 / 100 : ℝ) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * (Real.log N) ^ (sieveDimension + 5)) *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ N / 1000000000 := by
    have hm := mul_le_mul_of_nonneg_left hfixed5 (Real.rpow_nonneg hN0.le (98 / 100 : ℝ))
    nlinarith only [hm, hpow]
  have hpayNorm : N ^ (98 / 100 : ℝ) *
      smallJointNormalizationR n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ (1 / 1000000 : ℝ) * ((R : ℝ) - L) := by
    have hm := mul_le_mul_of_nonneg_left (smallJointNormalizationR_le_M0 A e hN)
      (by positivity : 0 ≤ N ^ (98 / 100 : ℝ))
    have hm' := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (sieveDimension : ℝ) ^ (4 * sieveDimension))
    nlinarith only [hm', hpay, hwindow]
  calc
    _ ≤ (N ^ (98 / 100 : ℝ) * smallJointNormalizationR n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N) *
        ((sieveDimension : ℝ) ^ (4 * sieveDimension) * KernelData.smoothL) := le_mul_of_one_le_right (by positivity) hmass
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right hpayNorm actual_smoothL_pos.le
      nlinarith only [hm]

def smallJointPrimeReference {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (L R : ℕ) : ℝ :=
  ((R : ℝ) - L) * KernelData.smoothL /
    (smallJointNormalizationR n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N * Real.log N)

def smallJointPrimeSum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ) : ℝ :=
  A.singlePrimeMoment (Finset.Ioc L R)
    (fun r ↦ if r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] then
      A.maynardWeight (SieveModel.jointSmallCoefficients A e N hN) r else 0) (e (.inl 0))

theorem smallJointPrimeReference_eq_zeroNormalization {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (L R : ℕ) :
    smallJointPrimeReference A e N L R =
      (((R : ℝ) - L) / zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N) *
        (frozenPrimeProductR (preSieveCutoff sieveDimension) A.modulus * Real.log N) * KernelData.smoothL *
          Mertens.preSievedPrimeProduct (rhoPrimeCutoff N) (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) := by
  unfold smallJointPrimeReference
  rw [← smallJointNormalization_common_scale e (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N]
  have ha := (smallJointNormalizationR_pos n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) hN).ne'
  have hv := (Real.log_pos hN).ne'
  have hf := (frozenPrimeProductR_pos (preSieveCutoff sieveDimension) A.modulus).ne'
  have hP := (preSievedPrimeProduct_pos (rhoPrimeCutoff N)
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)).ne'
  field_simp

theorem sieve_smallJoint_logMoment_normalized_error_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    |smallJointNormalizationR n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N *
      logPrimeMoment A (preSieveCutoff sieveDimension) L R
        (SieveModel.jointSmallCoefficients A e N (one_lt_of_quarter_le hN)) (e (.inl 0)) -
        ((R : ℝ) - L) * KernelData.smoothL| ≤ (2 / 1000000 : ℝ) * ((R : ℝ) - L) * KernelData.smoothL := by
  let a := smallJointNormalizationR n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N
  let X := (R : ℝ) - L
  let lam := SieveModel.jointSmallCoefficients A e N (one_lt_of_quarter_le hN)
  let H := logPrimeMoment A (preSieveCutoff sieveDimension) L R lam (e (.inl 0))
  let M := singlePrimeMain A (preSieveCutoff sieveDimension) lam (e (.inl 0))
  have hN1 := one_lt_of_quarter_le hN
  have ha : 0 < a := smallJointNormalizationR_pos _ _ _ _ hN1
  have hX : 0 < X := by dsimp [X]; linarith [Threshold.pos_of_quarter_le hN]
  have hLR : L ≤ R := by exact_mod_cast (show (L : ℝ) ≤ R by dsimp [X] at hX; linarith)
  have hround : |H - X * M| ≤ N ^ (98 / 100 : ℝ) :=
    sieve_smallJoint_logPrimeMoment_error_M0 A e (rhoPrimeCutoff N) hD hN L R hNL hLR hRN
  have hmain : |a * M - KernelData.smoothL| ≤ (1 / 10000000000 : ℝ) * KernelData.smoothL :=
    sieve_smallJointMain_real_error_M0 A e hD hN
  have hpay : a * N ^ (98 / 100 : ℝ) ≤ (1 / 1000000 : ℝ) * X * KernelData.smoothL := by
    simpa only [mul_comm] using sieve_smallJoint_rounding_normalized_M0 A e hD hN L R hwindow
  calc
    _ = |a * (H - X * M) + X * (a * M - KernelData.smoothL)| := by congr 1; dsimp [a, X, H, M, lam]; ring
    _ ≤ |a * (H - X * M)| + |X * (a * M - KernelData.smoothL)| := abs_add_le _ _
    _ = a * |H - X * M| + X * |a * M - KernelData.smoothL| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hX]
    _ ≤ a * N ^ (98 / 100 : ℝ) + X * ((1 / 10000000000 : ℝ) * KernelData.smoothL) :=
      add_le_add (mul_le_mul_of_nonneg_left hround ha.le) (mul_le_mul_of_nonneg_left hmain hX.le)
    _ ≤ _ := by nlinarith [mul_pos hX actual_smoothL_pos]

/-- The actual finite small-prime-square moment, with all progression and Fourier errors paid. -/
theorem sieve_smallJointPrime_bounds_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    0 < smallJointPrimeReference A e N L R ∧
      (1 - (1 / 100000 : ℝ)) * smallJointPrimeReference A e N L R ≤
        smallJointPrimeSum A e N (one_lt_of_quarter_le hN) L R ∧
      smallJointPrimeSum A e N (one_lt_of_quarter_le hN) L R ≤
        (1 + (1 / 100000 : ℝ)) * smallJointPrimeReference A e N L R := by
  let a := smallJointNormalizationR n (preSieveCutoff sieveDimension) A.modulus (rhoPrimeCutoff N) N
  let b := a * Real.log N
  let X := (R : ℝ) - L
  let S := smallJointPrimeSum A e N (one_lt_of_quarter_le hN) L R
  let H := logPrimeMoment A (preSieveCutoff sieveDimension) L R
    (SieveModel.jointSmallCoefficients A e N (one_lt_of_quarter_le hN)) (e (.inl 0))
  let Z := smallJointPrimeReference A e N L R
  have hN1 := one_lt_of_quarter_le hN
  have ha : 0 < a := smallJointNormalizationR_pos _ _ _ _ hN1
  have hb : 0 < b := mul_pos ha (Real.log_pos hN1)
  have hX : 0 < X := by dsimp [X]; linarith [Threshold.pos_of_quarter_le hN]
  have hZ : 0 < Z := div_pos (mul_pos hX actual_smoothL_pos) hb
  have heq : b * Z = X * KernelData.smoothL := by
    change b * (X * KernelData.smoothL / b) = _
    field_simp [hb.ne']
  have herr := abs_le.mp (sieve_smallJoint_logMoment_normalized_error_M0 A e hD hN L R hNL hRN hwindow)
  change -((2 / 1000000 : ℝ) * X * KernelData.smoothL) ≤ a * H - X * KernelData.smoothL ∧
    a * H - X * KernelData.smoothL ≤ (2 / 1000000 : ℝ) * X * KernelData.smoothL at herr
  have hlogs := sieve_smallJoint_log_sandwich_M0 A e (rhoPrimeCutoff N) hD hN L R hNL hRN
  change Real.log N * S ≤ H ∧ H ≤ (1 + 1 / 100000000 : ℝ) * Real.log N * S at hlogs
  have hl : b * S ≤ a * H := by
    have ht := mul_le_mul_of_nonneg_left hlogs.1 ha.le
    dsimp [b]
    nlinarith only [ht]
  have hu : a * H ≤ (1 + 1 / 100000000 : ℝ) * b * S := by
    have ht := mul_le_mul_of_nonneg_left hlogs.2 ha.le
    dsimp [b]
    nlinarith only [ht]
  refine ⟨hZ, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith [mul_pos hX actual_smoothL_pos]
  · apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith [mul_pos hX actual_smoothL_pos]

theorem sieve_smallJointPrimeSum_pos_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    0 < smallJointPrimeSum A e N (one_lt_of_quarter_le hN) L R := by
  obtain ⟨hZ, hl, _⟩ := sieve_smallJointPrime_bounds_M0 A e hD hN L R hNL hRN hwindow
  exact (mul_pos (by norm_num : (0 : ℝ) < 1 - 1 / 100000) hZ).trans_le hl

end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
