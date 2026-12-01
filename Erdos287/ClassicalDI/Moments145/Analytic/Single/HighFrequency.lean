import Erdos287.ClassicalDI.Moments145.Analytic.Single.EulerProduct
import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.HighFrequency
import Erdos287.SinglePrimeMoment.GlobalBound
import Erdos287.ClassicalDI.Moments145.Analytic.Single.LowFrequency
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues

namespace Erdos287.ClassicalDI.Moments145.Analytic.Single

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory Set Filter KernelData.Coefficients Erdos287.KernelIntegrals KernelData.Integrals ZeroMomentMellin EulerFactors

theorem primeDirichletTerm_continuous {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k) (N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    Continuous (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦ primeDirichletTerm A U i N x z.1 z.2) := by
  classical
  unfold primeDirichletTerm
  split_ifs
  · unfold BFMCoefficients.divisorMellinFactor BFMCoefficients.mellinExponential
    fun_prop
  · exact continuous_const

theorem markedPrimeFactor_eulerProduct_continuous {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {N : ℝ} (hN : 1 < N) :
    Continuous (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p z.1 z.2) := by
  have ht := continuous_tsum (fun x ↦ primeDirichletTerm_continuous A U i N x)
    ((tupleTotientMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).mul_left
      ((preSieveModulus U A.modulus).totient : ℝ)⁻¹)
    (fun x z ↦ primeDirichletTerm_norm_le A U i hN x z.1 z.2)
  have heq : (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p z.1 z.2) =
      fun z ↦ ((preSieveModulus U A.modulus).totient : ℂ) *
        ∑' x : (Fin k → ℕ) × (Fin k → ℕ), primeDirichletTerm A U i N x z.1 z.2 := by
    funext z
    rw [primeDirichletTerm_tsum_eulerProduct A U i hN, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (preSieveModulus_pos U A.modulus)).ne'), one_mul]
  rw [heq]
  exact continuous_const.mul ht

def normalizedMarkedEulerIntegrand {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k) (h δ N : ℝ)
    (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  (Real.log N : ℂ) ^ (k - 1) * kernelDensityPair k h δ z *
    ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p z.1 z.2

theorem normalizedMarkedEulerIntegrand_norm_le {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (h δ : ℝ) {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N) (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    ‖normalizedMarkedEulerIntegrand A U i h δ N z‖ ≤
      ((Real.log N) ^ k * (1 + Real.log N) ^ (12 * k)) * weightedPairNorm k h δ 0 z := by
  rw [normalizedMarkedEulerIntegrand, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_pos hN).le, weightedPairNorm_zero]
  have hprod := mul_le_mul_of_nonneg_left (markedPrimeFactor_eulerProduct_norm_le A U i hN hv z.1 z.2)
    (by positivity : 0 ≤ (Real.log N) ^ (k - 1) * ‖kernelDensityPair k h δ z‖)
  apply hprod.trans
  have hp := pow_le_pow_right₀ hv (Nat.sub_le k 1)
  nlinarith [mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ ‖kernelDensityPair k h δ z‖ * (1 + Real.log N) ^ (12 * k))]

theorem normalizedMarkedEulerIntegrand_integrable {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {h N : ℝ} (hh : 0 < h) (δ : ℝ) (hN : 1 < N) (hv : 1 ≤ Real.log N) :
    Integrable (normalizedMarkedEulerIntegrand A U i h δ N) := by
  have hm : Continuous (normalizedMarkedEulerIntegrand A U i h δ N) :=
    (continuous_const.mul ((kernelMellinDensity_continuous k hh δ).comp continuous_fst |>.mul
      ((kernelMellinDensity_continuous k hh δ).comp continuous_snd))).mul
      (markedPrimeFactor_eulerProduct_continuous A U i hN)
  apply ((weightedPairNorm_integrable k hh δ 0 (by unfold KernelData.Integrals.kernelDerivativeOrder; omega)).const_mul
    ((Real.log N) ^ k * (1 + Real.log N) ^ (12 * k))).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (normalizedMarkedEulerIntegrand_norm_le A U i h δ hN hv)

private theorem marked_frequency_decay (k m : ℕ) (hm : m = 60 * k + 60) {v : ℝ} (hv : 2 ≤ v) :
    (v ^ k * (1 + v) ^ (12 * k)) / (1 + v ^ (1 / 3 : ℝ)) ^ (m - 1) ≤
      (2 : ℝ) ^ (12 * k) * v⁻¹ := by
  let H := v ^ (1 / 3 : ℝ)
  have hv0 : 0 < v := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hcube : H ^ 3 = v := by
    dsimp [H]
    rw [← Real.rpow_mul_natCast hv0.le]
    norm_num
  have hnum : v ^ k * (1 + v) ^ (12 * k) ≤ (2 : ℝ) ^ (12 * k) * H ^ (39 * k) := by
    calc
      _ ≤ v ^ k * (2 * v) ^ (12 * k) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith : 1 + v ≤ 2 * v) _) (by positivity)
      _ = _ := by
        rw [mul_pow, ← hcube]
        rw [show 39 * k = 3 * k + 3 * (12 * k) by ring, pow_add, pow_mul, pow_mul]
        ring
  have hden : H ^ (39 * k + 3) ≤ (1 + H) ^ (m - 1) :=
    (pow_le_pow_right₀ hH (by omega)).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have hpay : (v ^ k * (1 + v) ^ (12 * k)) * v ≤ (2 : ℝ) ^ (12 * k) * (1 + H) ^ (m - 1) := by
    apply (mul_le_mul_of_nonneg_right hnum hv0.le).trans
    rw [← hcube, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left hden (by positivity)
  have hden0 : 0 < (1 + H) ^ (m - 1) := by positivity
  calc
    _ ≤ ((2 : ℝ) ^ (12 * k) * (1 + H) ^ (m - 1) / v) / (1 + H) ^ (m - 1) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hv0).mpr hpay) hden0.le
    _ = _ := by field_simp

attribute [local irreducible] sieveDimension

theorem sieve_normalizedMarkedEuler_highFrequency_bound (A : IntegerTemplate sieveDimension) (U : ℕ)
    (i : Fin sieveDimension) {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N) :
    (∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖normalizedMarkedEulerIntegrand A U i KernelData.kernelH δ N z‖) ≤
        (2 : ℝ) ^ (sieveDimension ^ 5 + 12 * sieveDimension) * (Real.log N)⁻¹ := by
  let H := (Real.log N) ^ (1 / 3 : ℝ)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hconst : 0 ≤ (Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension) := by positivity
  have hq : 0 + (KernelData.Integrals.kernelDerivativeOrder - 1) + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1 := by
    have he : KernelData.Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta KernelData.Integrals.kernelDerivativeOrder; rfl
    omega
  calc
    _ ≤ ∫ z in highFrequencySet sieveDimension H,
        ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension)) *
          weightedPairNorm sieveDimension KernelData.kernelH δ 0 z := by
      apply setIntegral_mono_on (normalizedMarkedEulerIntegrand_integrable A U i KernelData.kernelH_pos δ hN (by linarith)).norm.integrableOn
        (((weightedPairNorm_integrable _ KernelData.kernelH_pos δ 0 (by omega)).const_mul _).integrableOn)
        (measurableSet_highFrequencySet _ H)
      exact fun z _ ↦ normalizedMarkedEulerIntegrand_norm_le A U i _ _ hN (by linarith) z
    _ = ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension)) *
        ∫ z in highFrequencySet sieveDimension H, weightedPairNorm sieveDimension KernelData.kernelH δ 0 z := integral_const_mul _ _
    _ ≤ ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension)) *
        ((2 : ℝ) ^ (sieveDimension ^ 5) / (1 + H) ^ (KernelData.Integrals.kernelDerivativeOrder - 1)) :=
      mul_le_mul_of_nonneg_left (sieve_weightedPairNorm_tail_bound 0 (KernelData.Integrals.kernelDerivativeOrder - 1) hq hH) hconst
    _ ≤ _ := by
      have hd := marked_frequency_decay sieveDimension KernelData.Integrals.kernelDerivativeOrder
        (by delta KernelData.Integrals.kernelDerivativeOrder; rfl) hv
      have ht := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 : ℝ) ^ (sieveDimension ^ 5))
      rw [pow_add]
      dsimp [H] at *
      convert ht using 1 <;> ring

theorem retained_product_le {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (f : Fin k → ℝ)
    (hf : ∀ j, 1 ≤ f j) : (∏ j : Fin n, f (e (.inr j))) ≤ ∏ j : Fin k, f j := by
  rw [← e.prod_comp, Fintype.prod_sum_type]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun j _ ↦ (by linarith [hf (e (.inr j))]))
    (Finset.one_le_prod₀ fun j _ ↦ hf (e (.inl j)))

def normalizedMarkedPoleIntegrand {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ N : ℝ)
    (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  (Real.log N : ℂ) ^ n * kernelDensityPair k h δ z *
    poleTensor N (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j)))

theorem normalizedMarkedPoleIntegrand_norm_le {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (h δ : ℝ) {N : ℝ} (hN : 1 < N) (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    ‖normalizedMarkedPoleIntegrand e h δ N z‖ ≤ weightedPairNorm k h δ 1 z := by
  have hn := norm_scaled_pole_tensor hN (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j)))
  have hprod : (∏ j : Fin n, (1 + |z.1 (e (.inr j))|) * (1 + |z.2 (e (.inr j))|)) ≤
      ∏ j : Fin k, (1 + |z.1 j|) * (1 + |z.2 j|) :=
    retained_product_le e (fun j ↦ (1 + |z.1 j|) * (1 + |z.2 j|))
      (fun j ↦ by nlinarith [abs_nonneg (z.1 j), abs_nonneg (z.2 j),
        mul_nonneg (abs_nonneg (z.1 j)) (abs_nonneg (z.2 j))])
  have heq : normalizedMarkedPoleIntegrand e h δ N z = kernelDensityPair k h δ z *
      ((Real.log N : ℂ) ^ n * poleTensor N (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j)))) := by
    unfold normalizedMarkedPoleIntegrand
    ring
  rw [heq, norm_mul]
  apply (mul_le_mul_of_nonneg_left (hn.trans hprod) (norm_nonneg _)).trans_eq
  simp only [weightedPairNorm, weightedKernelNorm, frequencyWeight, kernelDensityPair, norm_mul,
    pow_one, Finset.prod_mul_distrib]
  ring

theorem normalizedMarkedPoleIntegrand_integrable {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h N : ℝ} (hh : 0 < h) (δ : ℝ) (hN : 1 < N) :
    Integrable (normalizedMarkedPoleIntegrand e h δ N) := by
  have hp : Measurable (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      poleTensor N (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j)))) := by
    unfold poleTensor ZetaApprox.coordinatePoleFactor BFMCoefficients.mellinShift
    fun_prop
  have hm : AEStronglyMeasurable (normalizedMarkedPoleIntegrand e h δ N) :=
    ((measurable_const.mul ((kernelMellinDensity_continuous k hh δ).measurable.comp measurable_fst |>.mul
      ((kernelMellinDensity_continuous k hh δ).measurable.comp measurable_snd))).mul hp).aestronglyMeasurable
  exact (weightedPairNorm_integrable k hh δ 1 (by unfold KernelData.Integrals.kernelDerivativeOrder; omega)).mono' hm
    (Eventually.of_forall (normalizedMarkedPoleIntegrand_norm_le e h δ hN))

private theorem marked_model_frequency_decay (k m : ℕ) (hm : m = 60 * k + 60) {v : ℝ} (hv : 2 ≤ v) :
    v ≤ (1 + v ^ (1 / 3 : ℝ)) ^ (m - 2) := by
  have hv0 : 0 ≤ v := by linarith
  have hH : 1 ≤ v ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  calc
    v = (v ^ (1 / 3 : ℝ)) ^ 3 := by rw [← Real.rpow_mul_natCast hv0]; norm_num
    _ ≤ (v ^ (1 / 3 : ℝ)) ^ (m - 2) := pow_le_pow_right₀ hH (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

theorem sieve_normalizedMarkedPole_highFrequency_bound {m n : ℕ}
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N) :
    (∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖normalizedMarkedPoleIntegrand e KernelData.kernelH δ N z‖) ≤
        (2 : ℝ) ^ (sieveDimension ^ 5) * (Real.log N)⁻¹ := by
  have hH : 0 ≤ (Real.log N) ^ (1 / 3 : ℝ) := by positivity
  have hq : 1 + (KernelData.Integrals.kernelDerivativeOrder - 2) + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1 := by
    have he : KernelData.Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta KernelData.Integrals.kernelDerivativeOrder; rfl
    omega
  calc
    _ ≤ ∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
        weightedPairNorm sieveDimension KernelData.kernelH δ 1 z := by
      apply setIntegral_mono_on (normalizedMarkedPoleIntegrand_integrable e KernelData.kernelH_pos δ hN).norm.integrableOn
        (weightedPairNorm_integrable _ KernelData.kernelH_pos δ 1 (by omega)).integrableOn
        (measurableSet_highFrequencySet _ _)
      exact fun z _ ↦ normalizedMarkedPoleIntegrand_norm_le e _ _ hN z
    _ ≤ (2 : ℝ) ^ (sieveDimension ^ 5) /
        (1 + (Real.log N) ^ (1 / 3 : ℝ)) ^ (KernelData.Integrals.kernelDerivativeOrder - 2) :=
      sieve_weightedPairNorm_tail_bound 1 (KernelData.Integrals.kernelDerivativeOrder - 2) hq hH
    _ ≤ _ := by
      have hd := marked_model_frequency_decay sieveDimension KernelData.Integrals.kernelDerivativeOrder (by delta KernelData.Integrals.kernelDerivativeOrder; rfl) hv
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) hd

theorem sieve_frozenMarkedEuler_highFrequency_bound (A : IntegerTemplate sieveDimension) (U : ℕ)
    (i : Fin sieveDimension) {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N) :
    (∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖frozenPrimeProduct U A.modulus ^ (sieveDimension - 1) *
        normalizedMarkedEulerIntegrand A U i KernelData.kernelH δ N z‖) ≤
        (2 : ℝ) ^ (sieveDimension ^ 5 + 12 * sieveDimension) * (Real.log N)⁻¹ := by
  have hF := normalizedMarkedEulerIntegrand_integrable A U i KernelData.kernelH_pos δ hN (by linarith)
  apply le_trans _ (sieve_normalizedMarkedEuler_highFrequency_bound A U i hN hv)
  apply setIntegral_mono_on (hF.const_mul _).norm.integrableOn hF.norm.integrableOn
    (measurableSet_highFrequencySet _ _)
  intro z _
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (frozenPrimeProduct_norm_le_one U A.modulus))

end

end Erdos287.ClassicalDI.Moments145.Analytic.Single
