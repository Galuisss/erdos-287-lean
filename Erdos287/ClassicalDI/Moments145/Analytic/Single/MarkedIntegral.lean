import Erdos287.ClassicalDI.Moments145.Analytic.Single.MainTerm
import Erdos287.SinglePrimeMoment.MarkedEuler

namespace Erdos287.ClassicalDI.Moments145.Analytic.Single

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory Filter KernelData.Coefficients ZeroMomentMellin EulerFactors Erdos287.KernelIntegrals KernelData.Integrals

theorem totientStateWeight_products_continuous {n W : ℕ} (N : ℝ) (a : PrimeDecoration n W) :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v z.1 z.2) a) := by
  unfold decorationProduct
  apply continuous_finsetProd
  intro p _
  cases a p <;> unfold totientStateWeight stateNumerator oneDivisorFactor BFMCoefficients.mellinExponential <;> fun_prop

theorem totientEulerProduct_continuous {n W : ℕ} {N : ℝ} (hN : 1 < N) :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∏' p : OutsidePrime W, primeLocalFactor p ((p : ℝ) - 1)
        (fun j ↦ BFMCoefficients.mellinShift N (z.1 j)) (fun j ↦ BFMCoefficients.mellinShift N (z.2 j))) := by
  have ht := continuous_tsum (fun a : PrimeDecoration n W ↦ totientStateWeight_products_continuous N a)
    ((tupleTotientMajorant_summable n (inv_pos.mpr (Real.log_pos hN))).comp_injective assemble_injective)
    (fun a z ↦ totientStateWeight_products_norm_le hN a z.1 z.2)
  have heq : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∏' p : OutsidePrime W, primeLocalFactor p ((p : ℝ) - 1)
        (fun j ↦ BFMCoefficients.mellinShift N (z.1 j)) (fun j ↦ BFMCoefficients.mellinShift N (z.2 j))) =
      fun z ↦ ∑' a : PrimeDecoration n W,
        decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v z.1 z.2) a :=
    funext fun z ↦ (totientEuler_hasProd hN z.1 z.2).tprod_eq
  rwa [heq]

def retainedEulerIntegrand {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (U D : ℕ) (h δ N : ℝ)
    (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  (Real.log N : ℂ) ^ n * kernelDensityPair k h δ z *
    ∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p ((p : ℝ) - 1)
      (fun j ↦ BFMCoefficients.mellinShift N (z.1 (e (.inr j)))) (fun j ↦ BFMCoefficients.mellinShift N (z.2 (e (.inr j))))

theorem retained_dimension_le {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) : n ≤ k := by
  have he := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin] at he
  omega

theorem retainedEulerIntegrand_norm_le {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (U D : ℕ)
    (h δ : ℝ) {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N) (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    ‖retainedEulerIntegrand e U D h δ N z‖ ≤
      ((Real.log N) ^ k * (1 + Real.log N) ^ (12 * k)) * weightedPairNorm k h δ 0 z := by
  have hnk := retained_dimension_le e
  have hpn := pow_le_pow_right₀ hv hnk
  have hpk := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log N by linarith) (Nat.mul_le_mul_left 12 hnk)
  rw [retainedEulerIntegrand, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_pos hN).le, weightedPairNorm_zero]
  have hlocal := totientEulerProduct_norm_le (W := preSieveModulus U D) hN hv
    (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j)))
  have hfactor := mul_le_mul hpn (hlocal.trans hpk) (norm_nonneg _) (by positivity : 0 ≤ (Real.log N) ^ k)
  have ht := mul_le_mul_of_nonneg_right hfactor (norm_nonneg (kernelDensityPair k h δ z))
  nlinarith only [ht]

theorem retainedEulerIntegrand_integrable {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (U D : ℕ)
    {h N : ℝ} (hh : 0 < h) (δ : ℝ) (hN : 1 < N) (hv : 1 ≤ Real.log N) :
    Integrable (retainedEulerIntegrand e U D h δ N) := by
  have he : Continuous (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      ((fun j : Fin n ↦ z.1 (e (.inr j))), fun j : Fin n ↦ z.2 (e (.inr j)))) := by fun_prop
  have hlocal := (totientEulerProduct_continuous (n := n) (W := preSieveModulus U D) hN).comp he
  have hkernel : Continuous (kernelDensityPair k h δ) :=
    ((kernelMellinDensity_continuous k hh δ).comp continuous_fst).mul
      ((kernelMellinDensity_continuous k hh δ).comp continuous_snd)
  have hm : Continuous (retainedEulerIntegrand e U D h δ N) := by
    unfold retainedEulerIntegrand
    exact (continuous_const.mul hkernel).mul hlocal
  exact ((weightedPairNorm_integrable k hh δ 0 (by unfold KernelData.Integrals.kernelDerivativeOrder; omega)).const_mul
    ((Real.log N) ^ k * (1 + Real.log N) ^ (12 * k))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall (retainedEulerIntegrand_norm_le e U D h δ hN hv))

private theorem retained_frequency_decay (k m : ℕ) (hm : m = 60 * k + 60) {v : ℝ} (hv : 2 ≤ v) :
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

theorem sieve_retainedEuler_highFrequency_bound {m n : ℕ}
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) (U D : ℕ) {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N) :
    (∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖retainedEulerIntegrand e U D KernelData.kernelH δ N z‖) ≤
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
      apply setIntegral_mono_on (retainedEulerIntegrand_integrable e U D KernelData.kernelH_pos δ hN (by linarith)).norm.integrableOn
        (((weightedPairNorm_integrable _ KernelData.kernelH_pos δ 0 (by omega)).const_mul _).integrableOn)
        (measurableSet_highFrequencySet _ H)
      exact fun z _ ↦ retainedEulerIntegrand_norm_le e U D _ _ hN (by linarith) z
    _ = ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension)) *
        ∫ z in highFrequencySet sieveDimension H, weightedPairNorm sieveDimension KernelData.kernelH δ 0 z := integral_const_mul _ _
    _ ≤ ((Real.log N) ^ sieveDimension * (1 + Real.log N) ^ (12 * sieveDimension)) *
        ((2 : ℝ) ^ (sieveDimension ^ 5) / (1 + H) ^ (KernelData.Integrals.kernelDerivativeOrder - 1)) :=
      mul_le_mul_of_nonneg_left (sieve_weightedPairNorm_tail_bound 0 (KernelData.Integrals.kernelDerivativeOrder - 1) hq hH) hconst
    _ ≤ _ := by
      have hd := retained_frequency_decay sieveDimension KernelData.Integrals.kernelDerivativeOrder
        (by delta KernelData.Integrals.kernelDerivativeOrder; rfl) hv
      have ht := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 : ℝ) ^ (sieveDimension ^ 5))
      rw [pow_add]
      dsimp [H] at *
      convert ht using 1 <;> ring

theorem retainedEuler_sub_pole_eq {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (U D : ℕ) (h δ : ℝ) {N : ℝ} (hN : 1 < N) (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    frozenPrimeProduct U D ^ n * retainedEulerIntegrand e U D h δ N z - normalizedMarkedPoleIntegrand e h δ N z =
      normalizedMarkedPoleIntegrand e h δ N z *
        ((∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p ((p : ℝ) - 1)
          (fun j ↦ BFMCoefficients.mellinShift N (z.1 (e (.inr j)))) (fun j ↦ BFMCoefficients.mellinShift N (z.2 (e (.inr j))))) /
          frozenPoleModel U D N (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j))) - 1) := by
  unfold retainedEulerIntegrand normalizedMarkedPoleIntegrand frozenPoleModel
  field_simp [poleTensor_ne_zero hN _ _, frozenPrimeProduct_ne_zero U D]

theorem sieve_frozenRetainedEuler_highFrequency_bound {m n : ℕ}
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) (U D : ℕ)
    {N : ℝ} (hN : 1 < N) (hv : 2 ≤ Real.log N) :
    (∫ z in highFrequencySet sieveDimension ((Real.log N) ^ (1 / 3 : ℝ)),
      ‖frozenPrimeProduct U D ^ n * retainedEulerIntegrand e U D KernelData.kernelH δ N z‖) ≤
        (2 : ℝ) ^ (sieveDimension ^ 5 + 12 * sieveDimension) * (Real.log N)⁻¹ := by
  have hF := retainedEulerIntegrand_integrable e U D KernelData.kernelH_pos δ hN (by linarith)
  apply le_trans _ (sieve_retainedEuler_highFrequency_bound e U D hN hv)
  apply setIntegral_mono_on (hF.const_mul _).norm.integrableOn hF.norm.integrableOn
    (measurableSet_highFrequencySet _ _)
  intro z _
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (frozenPrimeProduct_norm_le_one U D))

theorem normalizedMarkedPole_integral_general {m n : ℕ}
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) :
    (∫ z, normalizedMarkedPoleIntegrand e KernelData.kernelH δ N z) =
      (KernelData.Integrals.scaledSmoothMoment sieveDimension δ m n : ℂ) := by
  have heq : normalizedMarkedPoleIntegrand e KernelData.kernelH δ N =
      fun z ↦ (Real.log N : ℂ) ^ n * Model.markedPoleModel e N KernelData.kernelH δ z := by
    funext z
    unfold normalizedMarkedPoleIntegrand kernelDensityPair poleTensor Model.markedPoleModel
    simp only [Scalar.mellinShift_eq]
    ring
  rw [heq, integral_const_mul]
  exact Model.markedPoleModel_integral e (by have := Threshold.dimension_ge_26; omega)
    (by norm_num [δ]) hN

private theorem low_frequency_coefficient_budget (k : ℕ) (hk : 26 ≤ k) :
    1000 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 5) ≤ (2 : ℝ) ^ (k ^ 6) := by
  have hpoly : 1000 * k ^ 2 ≤ k ^ 5 := by
    have hk3 : 1000 ≤ k ^ 3 := (by norm_num : 1000 ≤ 10 ^ 3).trans (Nat.pow_le_pow_left (by omega) _)
    calc
      _ ≤ k ^ 3 * k ^ 2 := Nat.mul_le_mul_right _ hk3
      _ = _ := by ring
  have ht : 1000 * k ^ 2 * 2 ^ (k ^ 5) ≤ 2 ^ (k ^ 6) := by
    calc
      _ ≤ 2 ^ (k ^ 5) * 2 ^ (k ^ 5) := Nat.mul_le_mul_right _ (hpoly.trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 * k ^ 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have hm := Nat.mul_le_mul_right (k ^ 5) (show 2 ≤ k by omega)
        nlinarith [show k * k ^ 5 = k ^ 6 by ring])
  exact_mod_cast ht

private theorem high_frequency_coefficient_budget (k : ℕ) (hk : 26 ≤ k) :
    (2 : ℝ) ^ (k ^ 5 + 12 * k) + (2 : ℝ) ^ (k ^ 5) ≤ (2 : ℝ) ^ (k ^ 6) := by
  have hk5 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hlin : 12 * k + 1 ≤ k ^ 5 := (by nlinarith : 12 * k + 1 ≤ k ^ 2).trans hk5
  have hpow : k ^ 5 + 12 * k + 1 ≤ k ^ 6 := by
    have hm := Nat.mul_le_mul_right (k ^ 5) (show 2 ≤ k by omega)
    nlinarith [show k * k ^ 5 = k ^ 6 by ring]
  calc
    _ ≤ (2 : ℝ) ^ (k ^ 5 + 12 * k) + (2 : ℝ) ^ (k ^ 5 + 12 * k) := by
      exact add_le_add le_rfl (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_add_right (k ^ 5) (12 * k)))
    _ = (2 : ℝ) ^ (k ^ 5 + 12 * k + 1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hpow


attribute [local irreducible] M0

/-- The complete retained-coordinate Euler integral for the concrete BFM kernel. -/
theorem sieve_retainedEuler_error_M0 {m n D : ℕ}
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) (hn : 1 ≤ n) (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ‖(∫ z, frozenPrimeProduct (preSieveCutoff sieveDimension) D ^ n *
      retainedEulerIntegrand e (preSieveCutoff sieveDimension) D KernelData.kernelH δ N z) -
        (KernelData.Integrals.scaledSmoothMoment sieveDimension δ m n : ℂ)‖ ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) := by
  let k := sieveDimension
  let U := preSieveCutoff k
  let v := Real.log N
  let H := v ^ (1 / 3 : ℝ)
  let B : ℝ := (2 : ℝ) ^ (k ^ 5)
  let C : ℝ := (2 : ℝ) ^ (k ^ 5 + 12 * k)
  let P : ℝ := (2 : ℝ) ^ (k ^ 6)
  let E : ℝ := 1000 * (k : ℝ) ^ 2 *
    ((U : ℝ)⁻¹ + (1 + Real.log U + Real.log D) * v ^ (-(2 / 3 : ℝ)))
  let F : ((Fin k → ℝ) × (Fin k → ℝ)) → ℂ := fun z ↦
    frozenPrimeProduct U D ^ n * retainedEulerIntegrand e U D KernelData.kernelH δ N z
  let G : ((Fin k → ℝ) × (Fin k → ℝ)) → ℂ := normalizedMarkedPoleIntegrand e KernelData.kernelH δ N
  let T := highFrequencySet k H
  have hNone := one_lt_of_quarter_le hN
  have hv : 2 ≤ v := by
    have ht := Threshold.two_pow_le_log_of_quarter_le (e := 1)
      (by have hp := pow_pos sieveDimension_pos 10; omega) hN
    simpa only [pow_one] using ht
  have hE : 0 ≤ E := by
    have hlu := Real.log_natCast_nonneg U
    have hld := Real.log_natCast_nonneg D
    dsimp [E]
    positivity
  have hF := (retainedEulerIntegrand_integrable e U D KernelData.kernelH_pos δ hNone (by linarith)).const_mul
    (frozenPrimeProduct U D ^ n)
  have hG := normalizedMarkedPoleIntegrand_integrable e KernelData.kernelH_pos δ hNone
  have hW := weightedPairNorm_integrable k KernelData.kernelH_pos δ 1 (by
    have he : KernelData.Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta KernelData.Integrals.kernelDerivativeOrder; rfl
    omega)
  have hT := measurableSet_highFrequencySet k H
  have hpoint : ∀ z, ‖F z - G z‖ ≤ E * weightedPairNorm k KernelData.kernelH δ 1 z +
      T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z := by
    intro z
    by_cases hz : z ∈ T
    · rw [Set.indicator_of_mem hz]
      exact (norm_sub_le _ _).trans (le_add_of_nonneg_left (mul_nonneg hE (weightedPairNorm_nonneg _ _ _ _ _)))
    · have hs : ∀ i, |z.1 i| ≤ H := by
        intro i
        by_contra hi
        exact hz ⟨i, Or.inl (lt_of_not_ge hi)⟩
      have hs' : ∀ i, |z.2 i| ≤ H := by
        intro i
        by_contra hi
        exact hz ⟨i, Or.inr (lt_of_not_ge hi)⟩
      rw [Set.indicator_of_notMem hz, add_zero]
      change ‖frozenPrimeProduct U D ^ n * retainedEulerIntegrand e U D KernelData.kernelH δ N z -
        normalizedMarkedPoleIntegrand e KernelData.kernelH δ N z‖ ≤ _
      rw [retainedEuler_sub_pole_eq e U D _ _ hNone, norm_mul]
      have he := low_frequency_totientEuler_relative_error_M0 hn (retained_dimension_le e) hD hDbound hN
        (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j))) (fun j ↦ hs _) (fun j ↦ hs' _)
      calc
        _ ≤ weightedPairNorm k KernelData.kernelH δ 1 z * E := mul_le_mul
          (normalizedMarkedPoleIntegrand_norm_le e _ _ hNone z) he (norm_nonneg _) (weightedPairNorm_nonneg _ _ _ _ _)
        _ = _ := mul_comm _ _
  have hmajor : Integrable (fun z ↦ E * weightedPairNorm k KernelData.kernelH δ 1 z +
      T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z) := (hW.const_mul E).add ((hF.norm.add hG.norm).indicator hT)
  have hbound : (∫ z, ‖F z - G z‖) ≤ E * B + (C + B) * v⁻¹ := by
    calc
      _ ≤ ∫ z, E * weightedPairNorm k KernelData.kernelH δ 1 z +
          T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z := integral_mono (hF.sub hG).norm hmajor hpoint
      _ = E * (∫ z, weightedPairNorm k KernelData.kernelH δ 1 z) +
          ((∫ z in T, ‖F z‖) + ∫ z in T, ‖G z‖) := by
        calc
          _ = (∫ z, E * weightedPairNorm k KernelData.kernelH δ 1 z) +
              ∫ z, T.indicator (fun z ↦ ‖F z‖ + ‖G z‖) z :=
            integral_add (hW.const_mul E) ((hF.norm.add hG.norm).indicator hT)
          _ = _ := by
            rw [integral_const_mul, integral_indicator hT]
            congr 1
            exact integral_add hF.norm.integrableOn hG.norm.integrableOn
      _ ≤ E * B + (C * v⁻¹ + B * v⁻¹) := add_le_add
        (mul_le_mul_of_nonneg_left (sieve_weightedPairNorm_l1_bound 1 (by
          have he : KernelData.Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by delta KernelData.Integrals.kernelDerivativeOrder; rfl
          omega)) hE)
        (add_le_add (sieve_frozenRetainedEuler_highFrequency_bound e U D hNone hv) (sieve_normalizedMarkedPole_highFrequency_bound e hNone hv))
      _ = _ := by ring
  have hlow : 1000 * (k : ℝ) ^ 2 * B ≤ P := low_frequency_coefficient_budget k Threshold.dimension_ge_26
  have hhigh : C + B ≤ P := high_frequency_coefficient_budget k Threshold.dimension_ge_26
  have hbudget : E * B + (C + B) * v⁻¹ ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) := by
    apply le_trans _ (euler_error_budget_with_bad_primes hN hD hDbound)
    have hlu := Real.log_natCast_nonneg U
    have hld := Real.log_natCast_nonneg D
    have hloss : 0 ≤ (U : ℝ)⁻¹ + (1 + Real.log U + Real.log D) * v ^ (-(2 / 3 : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hlow hloss
    have h2 := mul_le_mul_of_nonneg_right hhigh (show 0 ≤ v⁻¹ by positivity)
    have h3 : 0 ≤ P * v ^ (-(1 / 3 : ℝ)) := by dsimp [P]; positivity
    dsimp [E, P, k, U, v] at *
    nlinarith
  rw [← normalizedMarkedPole_integral_general e hNone, ← integral_sub hF hG]
  exact (norm_integral_le_integral_norm _).trans (hbound.trans hbudget)

theorem sieve_twoMarkedEuler_error_M0 (A : IntegerTemplate sieveDimension)
    (i j : Fin sieveDimension) (hij : i ≠ j)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ‖(∫ z, frozenPrimeProduct (preSieveCutoff sieveDimension) A.modulus ^ (sieveDimension - 2) *
      retainedEulerIntegrand (SieveModelIntegral.twoMarkedEquiv i j hij) (preSieveCutoff sieveDimension)
        A.modulus KernelData.kernelH δ N z) - (KernelData.smoothL : ℂ)‖ ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) :=
  sieve_retainedEuler_error_M0 (SieveModelIntegral.twoMarkedEquiv i j hij)
    (by have := Threshold.dimension_ge_26; omega) A.modulus_pos hD hN

end

end Erdos287.ClassicalDI.Moments145.Analytic.Single
