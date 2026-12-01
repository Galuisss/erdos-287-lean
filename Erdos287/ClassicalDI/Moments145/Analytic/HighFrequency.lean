import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.EulerProduct
import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.KernelData.FourierBudget
import Erdos287.ClassicalDI.Moments145.ZeroRounding
import Erdos287.ZeroMomentMellin.GlobalBound
import Erdos287.ZeroMomentMellin.LowFrequency
import Erdos287.EulerFactors.ZetaModel
import Erdos287.ClassicalDI.Moments145.Analytic.Model.Normalization

namespace Erdos287.ClassicalDI.Moments145.Analytic

noncomputable section

open Erdos287.ZeroMomentMellin

open MeasureTheory Set Filter KernelData.Coefficients Erdos287.KernelIntegrals KernelData.Integrals EulerFactors

theorem weightedPairNorm_zero (k : ℕ) (h δ : ℝ) (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    weightedPairNorm k h δ 0 z = ‖kernelDensityPair k h δ z‖ := by
  simp [weightedPairNorm, weightedKernelNorm, frequencyWeight, kernelDensityPair]

theorem crtDirichletTerm_continuous {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    Continuous (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦ crtDirichletTerm A U N x z.1 z.2) := by
  unfold crtDirichletTerm BFMCoefficients.divisorMellinFactor BFMCoefficients.mellinExponential
  fun_prop

theorem primeDirichletFactor_eulerProduct_continuous {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {N : ℝ} (hN : 1 < N) :
    Continuous (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p z.1 z.2) := by
  have ht := continuous_tsum (fun x ↦ crtDirichletTerm_continuous A U N x)
    ((tuplePairMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).mul_left (preSieveModulus U A.modulus : ℝ)⁻¹)
    (fun x z ↦ crtDirichletTerm_norm_le A U hN x z.1 z.2)
  have heq : (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p z.1 z.2) =
      fun z ↦ (preSieveModulus U A.modulus : ℂ) *
        ∑' x : (Fin k → ℕ) × (Fin k → ℕ), crtDirichletTerm A U N x z.1 z.2 := by
    funext z
    rw [crtDirichletTerm_tsum_eulerProduct A U hN, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (preSieveModulus_pos U A.modulus).ne'), one_mul]
  rw [heq]
  exact continuous_const.mul ht

def normalizedEulerIntegrand {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (h δ N : ℝ)
    (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  (Real.log N : ℂ) ^ k * kernelDensityPair k h δ z *
    ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p z.1 z.2

theorem normalizedEulerIntegrand_norm_le {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (h δ : ℝ) {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N)
    (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    ‖normalizedEulerIntegrand A U h δ N z‖ ≤
      ((Real.log N) ^ k * (1 + Real.log N) ^ (6 * k)) * weightedPairNorm k h δ 0 z := by
  rw [normalizedEulerIntegrand, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_pos hN).le, weightedPairNorm_zero]
  have h := mul_le_mul_of_nonneg_left (primeDirichletFactor_eulerProduct_norm_le A U hN hv z.1 z.2)
    (by positivity : 0 ≤ (Real.log N) ^ k * ‖kernelDensityPair k h δ z‖)
  convert h using 1; ring

theorem normalizedEulerIntegrand_integrable {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {h N : ℝ} (hh : 0 < h) (δ : ℝ) (hN : 1 < N) (hv : 1 ≤ Real.log N) :
    Integrable (normalizedEulerIntegrand A U h δ N) := by
  have hm : Continuous (normalizedEulerIntegrand A U h δ N) :=
    (continuous_const.mul ((kernelMellinDensity_continuous k hh δ).comp continuous_fst |>.mul
      ((kernelMellinDensity_continuous k hh δ).comp continuous_snd))).mul
      (primeDirichletFactor_eulerProduct_continuous A U hN)
  apply ((weightedPairNorm_integrable k hh δ 0 (by unfold KernelData.Integrals.kernelDerivativeOrder; omega)).const_mul
    ((Real.log N) ^ k * (1 + Real.log N) ^ (6 * k))).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (normalizedEulerIntegrand_norm_le A U h δ hN hv)

private theorem dyadic_frequency_decay (k m : ℕ) (hm : m = 60 * k + 60) {v : ℝ} (hv : 2 ≤ v) :
    (v ^ k * (1 + v) ^ (6 * k)) / (1 + v ^ (1 / 3 : ℝ)) ^ (m - 1) ≤ v⁻¹ := by
  let H := v ^ (1 / 3 : ℝ)
  have hv0 : 0 < v := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hcube : H ^ 3 = v := by
    dsimp [H]
    rw [← Real.rpow_mul_natCast hv0.le]
    norm_num
  have hnum : v ^ k * (1 + v) ^ (6 * k) ≤ H ^ (39 * k) := by
    calc
      _ ≤ v ^ k * (v ^ 2) ^ (6 * k) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by nlinarith : 1 + v ≤ v ^ 2) _) (by positivity)
      _ = H ^ (39 * k) := by
        rw [← hcube, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
  have hden : H ^ (39 * k + 3) ≤ (1 + H) ^ (m - 1) :=
    (pow_le_pow_right₀ hH (by omega)).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have hpay : (v ^ k * (1 + v) ^ (6 * k)) * v ≤ (1 + H) ^ (m - 1) := by
    apply (mul_le_mul_of_nonneg_right hnum hv0.le).trans
    rw [← hcube, ← pow_add]
    exact hden
  apply (div_le_iff₀ (pow_pos (by linarith : 0 < 1 + H) _)).mpr
  apply (le_inv_mul_iff₀ hv0).mpr
  simpa only [mul_comm] using hpay

attribute [local irreducible] sieveDimension

theorem sieve_normalizedEuler_highFrequency_bound (A : IntegerTemplate sieveDimension) (U : ℕ)
    {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N) :
    (∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖normalizedEulerIntegrand A U KernelData.kernelH δ N z‖) ≤
        (2 : ℝ) ^ (sieveDimension ^ 5) * (Real.log N)⁻¹ := by
  let H := (Real.log N) ^ (1 / 3 : ℝ)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hconst : 0 ≤ (Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (6 * sieveDimension) := by positivity
  have hq : 0 + (KernelData.Integrals.kernelDerivativeOrder - 1) + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1 := by
    have he : KernelData.Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta KernelData.Integrals.kernelDerivativeOrder; rfl
    omega
  calc
    _ ≤ ∫ z in highFrequencySet sieveDimension H,
        ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (6 * sieveDimension)) *
          weightedPairNorm sieveDimension KernelData.kernelH δ 0 z := by
      apply setIntegral_mono_on (normalizedEulerIntegrand_integrable A U KernelData.kernelH_pos δ hN (by linarith)).norm.integrableOn
        (((weightedPairNorm_integrable _ KernelData.kernelH_pos δ 0 (by omega)).const_mul _).integrableOn)
        (measurableSet_highFrequencySet _ H)
      intro z _
      exact normalizedEulerIntegrand_norm_le A U _ _ hN (by linarith) z
    _ = ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (6 * sieveDimension)) *
        ∫ z in highFrequencySet sieveDimension H, weightedPairNorm sieveDimension KernelData.kernelH δ 0 z := integral_const_mul _ _
    _ ≤ ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (6 * sieveDimension)) *
        ((2 : ℝ) ^ (sieveDimension ^ 5) / (1 + H) ^ (KernelData.Integrals.kernelDerivativeOrder - 1)) :=
      mul_le_mul_of_nonneg_left (sieve_weightedPairNorm_tail_bound 0 (KernelData.Integrals.kernelDerivativeOrder - 1) hq hH) hconst
    _ ≤ _ := by
      have hd := dyadic_frequency_decay sieveDimension KernelData.Integrals.kernelDerivativeOrder
        (by delta KernelData.Integrals.kernelDerivativeOrder; rfl) hv
      dsimp [H]
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 : ℝ) ^ (sieveDimension ^ 5))

def normalizedPoleIntegrand (k : ℕ) (h δ N : ℝ) (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  (Real.log N : ℂ) ^ k * kernelDensityPair k h δ z * poleTensor N z.1 z.2

theorem normalizedPoleIntegrand_integrable (k : ℕ) {h N : ℝ} (hh : 0 < h) (δ : ℝ) (hN : 1 < N) :
    Integrable (normalizedPoleIntegrand k h δ N) := by
  have hi := (Model.poleModel_integrable k hN hh δ).const_mul ((Real.log N : ℂ) ^ k)
  unfold normalizedPoleIntegrand kernelDensityPair poleTensor
  simpa only [Model.poleModel, Scalar.mellinShift_eq, mul_assoc] using hi

theorem normalizedPoleIntegrand_norm_le (k : ℕ) (h δ : ℝ) {N : ℝ} (hN : 1 < N)
    (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    ‖normalizedPoleIntegrand k h δ N z‖ ≤ weightedPairNorm k h δ 1 z := by
  have hnorm := norm_scaled_pole_tensor hN z.1 z.2
  have heq : normalizedPoleIntegrand k h δ N z =
      kernelDensityPair k h δ z * ((Real.log N : ℂ) ^ k * poleTensor N z.1 z.2) := by
    unfold normalizedPoleIntegrand
    ring
  rw [heq, norm_mul]
  apply (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq
  simp only [weightedPairNorm, weightedKernelNorm, frequencyWeight, kernelDensityPair, norm_mul,
    pow_one, Finset.prod_mul_distrib]
  ring

private theorem model_frequency_decay (k m : ℕ) (hm : m = 60 * k + 60) {v : ℝ} (hv : 2 ≤ v) :
    v ≤ (1 + v ^ (1 / 3 : ℝ)) ^ (m - 2) := by
  have hv0 : 0 ≤ v := by linarith
  have hH : 1 ≤ v ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  calc
    v = (v ^ (1 / 3 : ℝ)) ^ 3 := by rw [← Real.rpow_mul_natCast hv0]; norm_num
    _ ≤ (v ^ (1 / 3 : ℝ)) ^ (m - 2) := pow_le_pow_right₀ hH (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

theorem sieve_normalizedPole_highFrequency_bound {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N) :
    (∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖normalizedPoleIntegrand sieveDimension KernelData.kernelH δ N z‖) ≤
        (2 : ℝ) ^ (sieveDimension ^ 5) * (Real.log N)⁻¹ := by
  have hH : 0 ≤ (Real.log N) ^ (1 / 3 : ℝ) := by positivity
  have hq : 1 + (KernelData.Integrals.kernelDerivativeOrder - 2) + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1 := by
    have he : KernelData.Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta KernelData.Integrals.kernelDerivativeOrder; rfl
    omega
  calc
    _ ≤ ∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
        weightedPairNorm sieveDimension KernelData.kernelH δ 1 z := by
      apply setIntegral_mono_on (normalizedPoleIntegrand_integrable _ KernelData.kernelH_pos δ hN).norm.integrableOn
        (weightedPairNorm_integrable _ KernelData.kernelH_pos δ 1 (by omega)).integrableOn
        (measurableSet_highFrequencySet _ _)
      exact fun z _ ↦ normalizedPoleIntegrand_norm_le _ _ _ hN z
    _ ≤ (2 : ℝ) ^ (sieveDimension ^ 5) /
        (1 + (Real.log N) ^ (1 / 3 : ℝ)) ^ (KernelData.Integrals.kernelDerivativeOrder - 2) :=
      sieve_weightedPairNorm_tail_bound 1 (KernelData.Integrals.kernelDerivativeOrder - 2) hq hH
    _ ≤ _ := by
      have hd := model_frequency_decay sieveDimension KernelData.Integrals.kernelDerivativeOrder (by delta KernelData.Integrals.kernelDerivativeOrder; rfl) hv
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) hd

theorem frozenPrimeProduct_norm_le_one (U D : ℕ) : ‖frozenPrimeProduct U D‖ ≤ 1 := by
  rw [frozenPrimeProduct, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_preSievePrimes hp).two_le
  have hi : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)
  have heq : (1 : ℂ) - 1 / p = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have : 0 ≤ (1 : ℝ) / p := by positivity
  linarith

theorem sieve_frozenEuler_highFrequency_bound (A : IntegerTemplate sieveDimension) (U : ℕ)
    {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N) :
    (∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖frozenPrimeProduct U A.modulus ^ sieveDimension * normalizedEulerIntegrand A U KernelData.kernelH δ N z‖) ≤
        (2 : ℝ) ^ (sieveDimension ^ 5) * (Real.log N)⁻¹ := by
  apply le_trans _ (sieve_normalizedEuler_highFrequency_bound A U hN hv)
  apply setIntegral_mono_on
    ((normalizedEulerIntegrand_integrable A U KernelData.kernelH_pos δ hN (by linarith)).const_mul _).norm.integrableOn
    (normalizedEulerIntegrand_integrable A U KernelData.kernelH_pos δ hN (by linarith)).norm.integrableOn
    (measurableSet_highFrequencySet _ _)
  intro z _
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (frozenPrimeProduct_norm_le_one U A.modulus))

end

end Erdos287.ClassicalDI.Moments145.Analytic
