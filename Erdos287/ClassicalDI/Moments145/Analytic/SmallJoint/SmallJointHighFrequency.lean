import Erdos287.ClassicalDI.Moments145.Analytic.Single.MarkedIntegral
import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues
import Erdos287.ClassicalDI.KernelData.SmallPrimeBudget
import Erdos287.SinglePrimeMoment.SmallJointHighFrequency
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.SmallJointFubini
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.SmallPrimeProduct
import Erdos287.SinglePrimeMoment.ProductShuffle

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory Set Filter KernelData.Coefficients ZeroMomentMellin Erdos287.KernelIntegrals KernelData.Integrals

theorem expandedSmallFrequency_continuous {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) :
    Continuous (expandedSmallFrequency e) := by
  apply continuous_pi
  intro i
  unfold expandedSmallFrequency
  cases e.symm i with
  | inl b => fin_cases b <;> simp only [Sum.elim_inl] <;> simp <;> fun_prop
  | inr r => simp only [Sum.elim_inr]; fun_prop

theorem augmentedKernelDensity_continuous (k : ℕ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (δ : ℝ) :
    Continuous (augmentedKernelDensity k h δ a) :=
  ((kernelMellinDensity_continuous k hh δ).comp continuous_fst).mul
    (((KernelData.Coefficients.smallPrimeMellinCoefficient_continuous ha).comp continuous_neg).comp continuous_snd)

theorem augmentedKernelDensityPair_continuous (k : ℕ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (δ : ℝ) :
    Continuous (augmentedKernelDensityPair k h δ a) :=
  ((augmentedKernelDensity_continuous k hh ha δ).comp continuous_fst).mul
    ((augmentedKernelDensity_continuous k hh ha δ).comp continuous_snd)

theorem smallCappedDirichletTerm_continuous {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (y : ℕ) (N : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    Continuous (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦ smallCappedDirichletTerm A U i j y N x z.1 z.2) := by
  classical
  unfold smallCappedDirichletTerm
  split_ifs
  · exact Single.primeDirichletTerm_continuous A U i N x
  · exact continuous_const

theorem markedCappedPrimeFactor_eulerProduct_continuous {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (i j : Fin k) (y : ℕ) {N : ℝ} (hN : 1 < N) :
    Continuous (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedCappedPrimeFactor N y i j p z.1 z.2) := by
  have ht := continuous_tsum (fun x ↦ smallCappedDirichletTerm_continuous A U i j y N x)
    ((tupleTotientMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).mul_left
      ((preSieveModulus U A.modulus).totient : ℝ)⁻¹)
    (fun x z ↦ smallCappedDirichletTerm_norm_le A U i j y hN x z.1 z.2)
  have heq : (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedCappedPrimeFactor N y i j p z.1 z.2) =
      fun z ↦ ((preSieveModulus U A.modulus).totient : ℂ) *
        ∑' x : (Fin k → ℕ) × (Fin k → ℕ), smallCappedDirichletTerm A U i j y N x z.1 z.2 := by
    funext z
    rw [smallCappedDirichletTerm_tsum_eulerProduct A U i j y hN, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (preSieveModulus_pos _ _)).ne'), one_mul]
  rw [heq]
  exact continuous_const.mul ht

def normalizedSmallJointEulerIntegrand {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) (h δ a N : ℝ)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) : ℂ :=
  smallJointScalar n U A.modulus y N * augmentedKernelDensityPair k h δ a z *
    ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p
      (expandedSmallFrequency e z.1) (expandedSmallFrequency e z.2)

theorem smallJointScalar_norm_le {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (U D y : ℕ)
    {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N)
    (hP : (Mertens.preSievedPrimeProduct y (preSieveModulus U D))⁻¹ ≤ (2 + Real.log N) ^ 4) :
    ‖smallJointScalar n U D y N‖ ≤ (2 + Real.log N) ^ 4 * (Real.log N) ^ k := by
  rw [smallJointScalar, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (preSievedPrimeProduct_pos y _).le, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_pos hN).le]
  have hf := pow_le_one₀ (norm_nonneg (frozenPrimeProduct U D)) (frozenPrimeProduct_norm_le_one U D) (n := n)
  have hpn := pow_le_pow_right₀ hv (Single.retained_dimension_le e)
  have hfirst := mul_le_mul hP hf (pow_nonneg (norm_nonneg _) _) (by positivity : 0 ≤ (2 + Real.log N) ^ 4)
  simpa only [mul_one] using mul_le_mul hfirst hpn (by positivity) (by positivity)

theorem augmentedWeightedPairNorm_zero (k : ℕ) (h δ a : ℝ)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) :
    augmentedWeightedPairNorm k h δ a 0 z = ‖augmentedKernelDensityPair k h δ a z‖ := by
  simp [augmentedWeightedPairNorm, augmentedWeightedKernelNorm, weightedKernelNorm, frequencyWeight,
    augmentedKernelDensityPair, augmentedKernelDensity]

theorem normalizedSmallJointEulerIntegrand_norm_le {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) (h δ a : ℝ) {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N)
    (hP : (Mertens.preSievedPrimeProduct y (preSieveModulus U A.modulus))⁻¹ ≤ (2 + Real.log N) ^ 4)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) :
    ‖normalizedSmallJointEulerIntegrand A U e y h δ a N z‖ ≤
      ((Real.log N) ^ k * (1 + Real.log N) ^ (12 * k) * (2 + Real.log N) ^ 4) *
        augmentedWeightedPairNorm k h δ a 0 z := by
  rw [normalizedSmallJointEulerIntegrand, norm_mul, norm_mul, augmentedWeightedPairNorm_zero]
  have hfactor := mul_le_mul (smallJointScalar_norm_le e U A.modulus y hN hv hP)
    (markedCappedPrimeFactor_eulerProduct_norm_le (W := preSieveModulus U A.modulus) hN hv y
      (e (.inl 0)) (e (.inl 1)) (expandedSmallFrequency e z.1) (expandedSmallFrequency e z.2)) (norm_nonneg _) (by positivity)
  have ht := mul_le_mul_of_nonneg_right hfactor (norm_nonneg (augmentedKernelDensityPair k h δ a z))
  nlinarith only [ht]

theorem normalizedSmallJointEulerIntegrand_integrable {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) {h a N : ℝ} (hh : 0 < h) (ha : 0 < a) (δ : ℝ)
    (hN : 1 < N) (hv : 1 ≤ Real.log N)
    (hP : (Mertens.preSievedPrimeProduct y (preSieveModulus U A.modulus))⁻¹ ≤ (2 + Real.log N) ^ 4) :
    Integrable (normalizedSmallJointEulerIntegrand A U e y h δ a N) := by
  have he : Continuous (fun z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ) ↦
      (expandedSmallFrequency e z.1, expandedSmallFrequency e z.2)) :=
    ((expandedSmallFrequency_continuous e).comp continuous_fst).prodMk
      ((expandedSmallFrequency_continuous e).comp continuous_snd)
  have hlocal := (markedCappedPrimeFactor_eulerProduct_continuous A U (e (.inl 0)) (e (.inl 1)) y hN).comp he
  have hm : Continuous (normalizedSmallJointEulerIntegrand A U e y h δ a N) :=
    (continuous_const.mul (augmentedKernelDensityPair_continuous k hh ha δ)).mul hlocal
  exact ((augmentedWeightedPairNorm_integrable k hh ha δ 0 (by unfold KernelData.Integrals.kernelDerivativeOrder; omega)).const_mul
    ((Real.log N) ^ k * (1 + Real.log N) ^ (12 * k) * (2 + Real.log N) ^ 4)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall (normalizedSmallJointEulerIntegrand_norm_le A U e y h δ a hN hv hP))

def augmentedPoleIntegrand {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ a N : ℝ)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) : ℂ :=
  Single.normalizedMarkedPoleIntegrand e h δ N (z.1.1, z.2.1) * KernelData.Coefficients.smallPrimeMellinDensity a z.1.2 * KernelData.Coefficients.smallPrimeMellinDensity a z.2.2

theorem augmentedPoleIntegrand_integrable {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h a N : ℝ} (hh : 0 < h) (ha : 0 < a) (δ : ℝ) (hN : 1 < N) : Integrable (augmentedPoleIntegrand e h δ a N) := by
  let f := fun z : ((Fin k → ℝ) × (Fin k → ℝ)) × (ℝ × ℝ) ↦
    Single.normalizedMarkedPoleIntegrand e h δ N z.1 * (KernelData.Coefficients.smallPrimeMellinDensity a z.2.1 * KernelData.Coefficients.smallPrimeMellinDensity a z.2.2)
  have hf : Integrable f := (Single.normalizedMarkedPoleIntegrand_integrable e hh δ hN).mul_prod
    ((KernelData.Coefficients.smallPrimeMellinDensity_integrable ha).mul_prod (KernelData.Coefficients.smallPrimeMellinDensity_integrable ha))
  have heq : augmentedPoleIntegrand e h δ a N = f ∘ smallPairShuffle (Fin k → ℝ) := by
    funext z
    change augmentedPoleIntegrand e h δ a N z = f (smallPairShuffle (Fin k → ℝ) z)
    rw [smallPairShuffle_apply]
    unfold augmentedPoleIntegrand
    dsimp only [f]
    ring
  rw [heq]
  exact ((smallPairShuffle_measurePreserving (Fin k → ℝ)).integrable_comp_emb (smallPairShuffle (Fin k → ℝ)).measurableEmbedding).mpr hf

theorem augmentedPoleIntegrand_integral {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {a : ℝ} (ha : 0 < a) (h δ N : ℝ) :
    (∫ z, augmentedPoleIntegrand e h δ a N z) = ∫ z, Single.normalizedMarkedPoleIntegrand e h δ N z := by
  let f := fun z : ((Fin k → ℝ) × (Fin k → ℝ)) × (ℝ × ℝ) ↦
    Single.normalizedMarkedPoleIntegrand e h δ N z.1 * (KernelData.Coefficients.smallPrimeMellinDensity a z.2.1 * KernelData.Coefficients.smallPrimeMellinDensity a z.2.2)
  have heq : (fun z ↦ augmentedPoleIntegrand e h δ a N z) = fun z ↦ f (smallPairShuffle (Fin k → ℝ) z) := by
    funext z
    change augmentedPoleIntegrand e h δ a N z = f (smallPairShuffle (Fin k → ℝ) z)
    rw [smallPairShuffle_apply]
    unfold augmentedPoleIntegrand
    dsimp only [f]
    ring
  rw [heq, integral_smallPairShuffle]
  have hp : (∫ z, f z) = (∫ z, Single.normalizedMarkedPoleIntegrand e h δ N z) *
      ∫ z : ℝ × ℝ, KernelData.Coefficients.smallPrimeMellinDensity a z.1 * KernelData.Coefficients.smallPrimeMellinDensity a z.2 := by
    dsimp only [f]
    exact integral_prod_mul (Single.normalizedMarkedPoleIntegrand e h δ N)
      (fun z : ℝ × ℝ ↦ KernelData.Coefficients.smallPrimeMellinDensity a z.1 * KernelData.Coefficients.smallPrimeMellinDensity a z.2)
  have hs : (∫ z : ℝ × ℝ, KernelData.Coefficients.smallPrimeMellinDensity a z.1 * KernelData.Coefficients.smallPrimeMellinDensity a z.2) =
      (∫ u, KernelData.Coefficients.smallPrimeMellinDensity a u) * ∫ u, KernelData.Coefficients.smallPrimeMellinDensity a u := integral_prod_mul _ _
  rw [hp, hs, KernelData.Coefficients.smallPrimeMellinDensity_mass ha]
  simp

theorem normalizedSmallJointMain_eq_integral {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) {h δ a N : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) :
    smallJointNormalization n U A.modulus y N *
      (singlePrimeMain A U (jointSmallCoefficients e (preSieveModulus U A.modulus) y h δ a N hh ha hN) (e (.inl 0)) : ℂ) =
        ∫ z, normalizedSmallJointEulerIntegrand A U e y h δ a N z := by
  rw [smallJointMain_eq_cappedEuler_integral A U e y hh ha hN]
  unfold smallJointNormalization
  have hφ : ((preSieveModulus U A.modulus).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (preSieveModulus_pos U A.modulus)).ne'
  have hcancel (x : ℂ) : ((preSieveModulus U A.modulus).totient : ℂ) * smallJointScalar n U A.modulus y N *
      (((preSieveModulus U A.modulus).totient : ℂ)⁻¹ * x) = smallJointScalar n U A.modulus y N * x := by
    field_simp
  rw [hcancel, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by unfold normalizedSmallJointEulerIntegrand; ring

theorem augmentedPoleIntegrand_norm_le {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (h δ a : ℝ) {N : ℝ} (hN : 1 < N) (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) :
    ‖augmentedPoleIntegrand e h δ a N z‖ ≤ augmentedWeightedPairNorm k h δ a 1 z := by
  rw [augmentedPoleIntegrand, norm_mul, norm_mul]
  have h1 : ‖KernelData.Coefficients.smallPrimeMellinDensity a z.1.2‖ ≤ (1 + |z.1.2|) * ‖KernelData.Coefficients.smallPrimeMellinDensity a z.1.2‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg z.1.2])
  have h2 : ‖KernelData.Coefficients.smallPrimeMellinDensity a z.2.2‖ ≤ (1 + |z.2.2|) * ‖KernelData.Coefficients.smallPrimeMellinDensity a z.2.2‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg z.2.2])
  have hw0 := weightedPairNorm_nonneg k h δ 1 (z.1.1, z.2.1)
  have hupper0 : 0 ≤ weightedPairNorm k h δ 1 (z.1.1, z.2.1) *
      ((1 + |z.1.2|) * ‖KernelData.Coefficients.smallPrimeMellinDensity a z.1.2‖) := mul_nonneg hw0 (by positivity)
  have ht := mul_le_mul (mul_le_mul (Single.normalizedMarkedPoleIntegrand_norm_le e h δ hN (z.1.1, z.2.1)) h1
    (norm_nonneg _) hw0) h2 (norm_nonneg _) hupper0
  convert ht using 1
  unfold augmentedWeightedPairNorm augmentedWeightedKernelNorm weightedPairNorm
  simp only [pow_one]
  ring

private theorem smallJoint_frequency_decay (k m : ℕ) (hm : m = 60 * k + 60) {v : ℝ} (hv : 2 ≤ v) :
    (v ^ k * (1 + v) ^ (12 * k) * (2 + v) ^ 4) / (1 + v ^ (1 / 3 : ℝ)) ^ (m - 1) ≤
      (2 : ℝ) ^ (12 * k + 4) * v⁻¹ := by
  let H := v ^ (1 / 3 : ℝ)
  have hv0 : 0 < v := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hc : H ^ 3 = v := by dsimp [H]; rw [← Real.rpow_mul_natCast hv0.le]; norm_num
  have hnum : v ^ k * (1 + v) ^ (12 * k) * (2 + v) ^ 4 ≤ (2 : ℝ) ^ (12 * k + 4) * H ^ (39 * k + 12) := by
    calc
      _ ≤ v ^ k * (2 * v) ^ (12 * k) * (2 * v) ^ 4 := by gcongr <;> linarith
      _ = (2 : ℝ) ^ (12 * k + 4) * v ^ (13 * k + 4) := by
        rw [show 13 * k + 4 = k + 12 * k + 4 by omega, pow_add, pow_add, pow_add, mul_pow, mul_pow]
        ring
      _ = _ := by rw [← hc, ← pow_mul]; congr 1; ring
  have hden : H ^ (39 * k + 15) ≤ (1 + H) ^ (m - 1) :=
    (pow_le_pow_right₀ hH (by omega)).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have hpay : (v ^ k * (1 + v) ^ (12 * k) * (2 + v) ^ 4) * v ≤ (2 : ℝ) ^ (12 * k + 4) * (1 + H) ^ (m - 1) := by
    apply (mul_le_mul_of_nonneg_right hnum hv0.le).trans
    rw [← hc, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.add_assoc, Nat.reduceAdd] using hden) (by positivity)
  have hden0 : 0 < (1 + H) ^ (m - 1) := by positivity
  calc
    _ ≤ ((2 : ℝ) ^ (12 * k + 4) * (1 + H) ^ (m - 1) / v) / (1 + H) ^ (m - 1) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hv0).mpr hpay) hden0.le
    _ = _ := by field_simp

attribute [local irreducible] sieveDimension M0

theorem sieve_augmentedPole_integral {n : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) :
    (∫ z, augmentedPoleIntegrand e KernelData.kernelH δ (δ ^ 2) N z) =
      (KernelData.Integrals.scaledSmoothMoment sieveDimension δ 2 n : ℂ) := by
  rw [augmentedPoleIntegrand_integral e (by norm_num [δ])]
  exact Single.normalizedMarkedPole_integral_general e hN

theorem sieve_augmentedPole_highFrequency_bound {m n : ℕ}
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N) :
    (∫ z in augmentedHighFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖augmentedPoleIntegrand e KernelData.kernelH δ (δ ^ 2) N z‖) ≤
        (2 : ℝ) ^ (sieveDimension ^ 5 + 2 * sieveDimension ^ 3) * (Real.log N)⁻¹ := by
  have ha : 0 < δ ^ 2 := by norm_num [δ]
  let H := (Real.log N) ^ (1 / 3 : ℝ)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hH1 : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hc : H ^ 3 = Real.log N := by
    dsimp [H]
    rw [← Real.rpow_mul_natCast (Real.log_pos hN).le]
    norm_num
  have hq : 1 + (KernelData.Integrals.kernelDerivativeOrder - 2) + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1 := by
    have hm : KernelData.Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta KernelData.Integrals.kernelDerivativeOrder; rfl
    omega
  have hden : Real.log N ≤ (1 + H) ^ (KernelData.Integrals.kernelDerivativeOrder - 2) := by
    rw [← hc]
    exact (pow_le_pow_left₀ hH (by linarith) 3).trans
      (pow_le_pow_right₀ (by linarith) (by
        have hm : KernelData.Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta KernelData.Integrals.kernelDerivativeOrder; rfl
        omega))
  calc
    _ ≤ ∫ z in augmentedHighFrequencySet sieveDimension H,
        augmentedWeightedPairNorm sieveDimension KernelData.kernelH δ (δ ^ 2) 1 z := by
      apply setIntegral_mono_on (augmentedPoleIntegrand_integrable e KernelData.kernelH_pos ha δ hN).norm.integrableOn
        (augmentedWeightedPairNorm_integrable _ KernelData.kernelH_pos ha δ 1 (by omega)).integrableOn
        (measurableSet_augmentedHighFrequencySet _ H)
      exact fun z _ ↦ augmentedPoleIntegrand_norm_le e _ _ _ hN z
    _ ≤ (2 : ℝ) ^ (sieveDimension ^ 5 + 2 * sieveDimension ^ 3) / (1 + H) ^ (KernelData.Integrals.kernelDerivativeOrder - 2) :=
      sieve_augmentedWeightedPairNorm_tail_bound 1 (KernelData.Integrals.kernelDerivativeOrder - 2) hq hH
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (by positivity : 0 < (1 + H) ^ (KernelData.Integrals.kernelDerivativeOrder - 2)) (Real.log_pos hN)).mpr hden) (by positivity)

theorem sieve_smallJoint_highFrequency_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (∫ z in augmentedHighFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖normalizedSmallJointEulerIntegrand A (preSieveCutoff sieveDimension) e (rhoPrimeCutoff N)
        KernelData.kernelH δ (δ ^ 2) N z‖) ≤
      (2 : ℝ) ^ (sieveDimension ^ 5 + 2 * sieveDimension ^ 3 + 12 * sieveDimension + 4) * (Real.log N)⁻¹ := by
  have hN1 := one_lt_of_quarter_le hN
  have hv : 2 ≤ Real.log N := by
    have ht := Threshold.two_pow_le_log_of_quarter_le (e := 1) (by have hp := pow_pos sieveDimension_pos 10; omega) hN
    simpa only [pow_one] using ht
  have ha : 0 < δ ^ 2 := by norm_num [δ]
  have hP := smallPrimeProduct_inv_bound_M0 A hN
  let H := (Real.log N) ^ (1 / 3 : ℝ)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hconst : 0 ≤ (Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension) * (2 + Real.log N) ^ 4 := by positivity
  have hq : 0 + (KernelData.Integrals.kernelDerivativeOrder - 1) + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1 := by
    have hm : KernelData.Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta KernelData.Integrals.kernelDerivativeOrder; rfl
    omega
  calc
    _ ≤ ∫ z in augmentedHighFrequencySet sieveDimension H,
        ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension) * (2 + Real.log N) ^ 4) *
          augmentedWeightedPairNorm sieveDimension KernelData.kernelH δ (δ ^ 2) 0 z := by
      apply setIntegral_mono_on
        (normalizedSmallJointEulerIntegrand_integrable A _ e _ KernelData.kernelH_pos ha δ hN1 (by linarith) hP).norm.integrableOn
        ((augmentedWeightedPairNorm_integrable _ KernelData.kernelH_pos ha δ 0 (by omega)).const_mul _).integrableOn
        (measurableSet_augmentedHighFrequencySet _ H)
      exact fun z _ ↦ normalizedSmallJointEulerIntegrand_norm_le A _ e _ _ _ _ hN1 (by linarith) hP z
    _ = ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension) * (2 + Real.log N) ^ 4) *
        ∫ z in augmentedHighFrequencySet sieveDimension H, augmentedWeightedPairNorm sieveDimension KernelData.kernelH δ (δ ^ 2) 0 z := integral_const_mul _ _
    _ ≤ ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension) * (2 + Real.log N) ^ 4) *
        ((2 : ℝ) ^ (sieveDimension ^ 5 + 2 * sieveDimension ^ 3) / (1 + H) ^ (KernelData.Integrals.kernelDerivativeOrder - 1)) :=
      mul_le_mul_of_nonneg_left (sieve_augmentedWeightedPairNorm_tail_bound 0 (KernelData.Integrals.kernelDerivativeOrder - 1) hq hH) hconst
    _ ≤ _ := by
      have hd := smallJoint_frequency_decay sieveDimension KernelData.Integrals.kernelDerivativeOrder (by delta KernelData.Integrals.kernelDerivativeOrder; rfl) hv
      have ht := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 : ℝ) ^ (sieveDimension ^ 5 + 2 * sieveDimension ^ 3))
      rw [show sieveDimension ^ 5 + 2 * sieveDimension ^ 3 + 12 * sieveDimension + 4 =
        (sieveDimension ^ 5 + 2 * sieveDimension ^ 3) + (12 * sieveDimension + 4) by omega, pow_add]
      dsimp [H] at *
      convert ht using 1 <;> ring

end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
