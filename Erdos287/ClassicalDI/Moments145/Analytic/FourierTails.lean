import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.KernelData.FourierBudget
import Erdos287.ClassicalDI.Moments145.ZeroRounding
import Erdos287.ClassicalDI.KernelData.Coefficients.MellinCoefficients
import Erdos287.ClassicalDI.Moments145.Analytic.Fubini

namespace Erdos287.ClassicalDI.Moments145.Analytic

noncomputable section

open Erdos287.ZeroMomentMellin

open MeasureTheory Set Filter KernelData.Coefficients Erdos287.KernelIntegrals KernelData.Integrals

def weightedMellinNorm (h : ℝ) (j r : ℕ) (s : ℝ) : ℝ :=
  ‖KernelData.Coefficients.mellinDensity h j s‖ * (1 + |s|) ^ r

theorem weightedMellinNorm_integrable {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) : Integrable (weightedMellinNorm h j r) := by
  have hc : Continuous (weightedMellinNorm h j r) :=
    (((KernelData.Coefficients.mellinCoefficient_continuous hh j).comp continuous_neg).norm).mul (by fun_prop)
  apply (integrable_inv_one_add_sq.const_mul (KernelData.Coefficients.fourierDecayBudget h j (r + 2))).mono'
    hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold weightedMellinNorm; positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hb := KernelData.Coefficients.mellinCoefficient_weighted_bound hh j (r + 2) hr (-s)
  simp only [abs_neg] at hb
  have hden : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  calc
    _ ≤ weightedMellinNorm h j r s * (1 + |s|) ^ 2 :=
      mul_le_mul_of_nonneg_left hden (by unfold weightedMellinNorm; positivity)
    _ = (1 + |s|) ^ (r + 2) * ‖KernelData.Coefficients.mellinCoefficient h j (-s)‖ := by
      rw [weightedMellinNorm, KernelData.Coefficients.mellinDensity, pow_add]
      ring
    _ ≤ _ := hb

theorem weightedMellinNorm_l1_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) :
    (∫ s, weightedMellinNorm h j r s) ≤ Real.pi * KernelData.Coefficients.fourierDecayBudget h j (r + 2) := by
  calc
    _ ≤ ∫ s : ℝ, KernelData.Coefficients.fourierDecayBudget h j (r + 2) * (1 + s ^ 2)⁻¹ := by
      apply integral_mono (weightedMellinNorm_integrable hh j r hr) (integrable_inv_one_add_sq.const_mul _)
      intro s
      have hb := KernelData.Coefficients.mellinCoefficient_weighted_bound hh j (r + 2) hr (-s)
      simp only [abs_neg] at hb
      apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
      calc
        _ ≤ weightedMellinNorm h j r s * (1 + |s|) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_abs s, abs_nonneg s])
            (by unfold weightedMellinNorm; positivity)
        _ = (1 + |s|) ^ (r + 2) * ‖KernelData.Coefficients.mellinCoefficient h j (-s)‖ := by
          rw [weightedMellinNorm, KernelData.Coefficients.mellinDensity, pow_add]
          ring
        _ ≤ _ := hb
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

def frequencyWeight (k r : ℕ) (s : Fin k → ℝ) : ℝ := ∏ i, (1 + |s i|) ^ r

def weightedKernelNorm (k : ℕ) (h δ : ℝ) (r : ℕ) (s : Fin k → ℝ) : ℝ :=
  ‖KernelData.Coefficients.kernelMellinDensity k h δ s‖ * frequencyWeight k r s

theorem kernelMellinDensity_continuous (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    Continuous (KernelData.Coefficients.kernelMellinDensity k h δ) := by
  classical
  unfold KernelData.Coefficients.kernelMellinDensity
  apply continuous_finsetSum
  intro j _
  split_ifs
  · apply continuous_finsetProd
    intro i _
    exact ((KernelData.Coefficients.mellinCoefficient_continuous hh (j i)).comp continuous_neg).comp (continuous_apply i)
  · exact continuous_const

theorem weightedKernelNorm_nonneg (k : ℕ) (h δ : ℝ) (r : ℕ) (s : Fin k → ℝ) :
    0 ≤ weightedKernelNorm k h δ r s := by unfold weightedKernelNorm frequencyWeight; positivity

theorem weightedKernelNorm_le (k : ℕ) (h δ : ℝ) (r : ℕ) (s : Fin k → ℝ) :
    weightedKernelNorm k h δ r s ≤ ∑ j : Fin k → Fin k, ∏ i, weightedMellinNorm h (j i) r (s i) := by
  classical
  have hnorm : ‖KernelData.Coefficients.kernelMellinDensity k h δ s‖ ≤
      ∑ j : Fin k → Fin k, ∏ i, ‖KernelData.Coefficients.mellinDensity h (j i) (s i)‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact (norm_prod _ _).le
    · simp only [norm_zero]
      exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc
    _ ≤ (∑ j : Fin k → Fin k, ∏ i, ‖KernelData.Coefficients.mellinDensity h (j i) (s i)‖) * frequencyWeight k r s :=
      mul_le_mul_of_nonneg_right hnorm (by unfold frequencyWeight; positivity)
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact (Finset.prod_mul_distrib).symm

theorem weightedKernelNorm_integrable (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) (r : ℕ)
    (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) : Integrable (weightedKernelNorm k h δ r) := by
  have hi : ∀ j : Fin k → Fin k, Integrable (fun s : Fin k → ℝ ↦ ∏ i, weightedMellinNorm h (j i) r (s i)) :=
    fun j ↦ Integrable.fintype_prod fun i ↦ weightedMellinNorm_integrable hh (j i) r hr
  have hs := integrable_finsetSum Finset.univ (fun j _ ↦ hi j)
  apply hs.mono'
  · exact ((kernelMellinDensity_continuous k hh δ).norm.mul (by unfold frequencyWeight; fun_prop)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (weightedKernelNorm_nonneg _ _ _ _ _)]
    exact weightedKernelNorm_le k h δ r s

theorem weightedKernelNorm_l1_bound (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) (r : ℕ)
    (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) {B : ℝ} (_hB : 0 ≤ B)
    (hbudget : ∀ j : Fin k, (∫ s, weightedMellinNorm h j r s) ≤ B) :
    (∫ s, weightedKernelNorm k h δ r s) ≤ (k : ℝ) ^ k * B ^ k := by
  have hi : ∀ j : Fin k → Fin k, Integrable (fun s : Fin k → ℝ ↦ ∏ i, weightedMellinNorm h (j i) r (s i)) :=
    fun j ↦ Integrable.fintype_prod fun i ↦ weightedMellinNorm_integrable hh (j i) r hr
  calc
    _ ≤ ∫ s : Fin k → ℝ, ∑ j : Fin k → Fin k, ∏ i, weightedMellinNorm h (j i) r (s i) :=
      integral_mono (weightedKernelNorm_integrable k hh δ r hr)
        (integrable_finsetSum Finset.univ (fun j _ ↦ hi j)) (weightedKernelNorm_le k h δ r)
    _ = ∑ j : Fin k → Fin k, ∫ s : Fin k → ℝ, ∏ i, weightedMellinNorm h (j i) r (s i) :=
      integral_finsetSum _ (fun j _ ↦ hi j)
    _ = ∑ j : Fin k → Fin k, ∏ i : Fin k, ∫ s : ℝ, weightedMellinNorm h (j i) r s := by
      apply Finset.sum_congr rfl
      intro j _
      exact integral_fintype_prod_volume_eq_prod (fun (i : Fin k) (s : ℝ) ↦ weightedMellinNorm h (j i) r s)
    _ ≤ ∑ _j : Fin k → Fin k, B ^ k := by
      apply Finset.sum_le_sum
      intro j _
      have hp : (∏ i : Fin k, ∫ s : ℝ, weightedMellinNorm h (j i) r s) ≤ ∏ _i : Fin k, B := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact integral_nonneg (fun s : ℝ ↦ by unfold weightedMellinNorm; positivity)
        · intro i _
          exact hbudget (j i)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp
    _ = _ := by simp

def weightedPairNorm (k : ℕ) (h δ : ℝ) (r : ℕ) (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℝ :=
  weightedKernelNorm k h δ r z.1 * weightedKernelNorm k h δ r z.2

theorem weightedPairNorm_integrable (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) (r : ℕ)
    (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) : Integrable (weightedPairNorm k h δ r) :=
  (weightedKernelNorm_integrable k hh δ r hr).mul_prod (weightedKernelNorm_integrable k hh δ r hr)

theorem weightedPairNorm_l1_bound (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) (r : ℕ)
    (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) {B : ℝ} (hB : 0 ≤ B)
    (hbudget : ∀ j : Fin k, (∫ s, weightedMellinNorm h j r s) ≤ B) :
    (∫ z, weightedPairNorm k h δ r z) ≤ ((k : ℝ) ^ k * B ^ k) ^ 2 := by
  calc
    _ = (∫ s, weightedKernelNorm k h δ r s) * ∫ s, weightedKernelNorm k h δ r s :=
      integral_prod_mul (weightedKernelNorm k h δ r) (weightedKernelNorm k h δ r)
    _ ≤ _ := by
      rw [← pow_two]
      apply pow_le_pow_left₀ (integral_nonneg fun _ ↦ weightedKernelNorm_nonneg _ _ _ _ _) _ 2
      exact weightedKernelNorm_l1_bound k hh δ r hr hB hbudget

attribute [local irreducible] sieveDimension

theorem sieve_weightedMellinNorm_l1_bound (j : Fin sieveDimension) (r : ℕ)
    (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) :
    (∫ s, weightedMellinNorm KernelData.kernelH j r s) ≤ 4 * (2 : ℝ) ^ (sieveDimension ^ 3) := by
  apply (weightedMellinNorm_l1_bound KernelData.kernelH_pos j r hr).trans
  exact mul_le_mul Real.pi_lt_four.le (KernelData.sieve_fourierDecayBudget_le j hr)
    (KernelData.Coefficients.fourierDecayBudget_nonneg KernelData.kernelH_pos j _) (by norm_num)

private theorem tensor_budget (k : ℕ) (hk : 26 ≤ k) :
    (((k : ℝ) ^ k) * (4 * (2 : ℝ) ^ (k ^ 3)) ^ k) ^ 2 ≤ (2 : ℝ) ^ (k ^ 5) := by
  have htwo : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self.le
  have hB : 4 * (2 : ℝ) ^ (k ^ 3) = (2 : ℝ) ^ (k ^ 3 + 2) := by rw [pow_add]; norm_num; ring
  have he : 2 * (k * k + k * (k ^ 3 + 2)) ≤ k ^ 5 := by
    have hkpos : 0 < k := by omega
    have hk4 : k ≤ k ^ 4 := Nat.le_self_pow (by decide) k
    have hk24 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right hkpos (by decide)
    calc
      2 * (k * k + k * (k ^ 3 + 2)) = 2 * k ^ 2 + 2 * k ^ 4 + 4 * k := by ring
      _ ≤ 8 * k ^ 4 := by omega
      _ ≤ k * k ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ 5 := by ring
  calc
    _ ≤ (((2 : ℝ) ^ k) ^ k * (4 * (2 : ℝ) ^ (k ^ 3)) ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) htwo k) (by positivity)) 2
    _ = (2 : ℝ) ^ (2 * (k * k + k * (k ^ 3 + 2))) := by
      rw [hB, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) he

theorem sieve_weightedPairNorm_l1_bound (r : ℕ) (hr : r + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) :
    (∫ z, weightedPairNorm sieveDimension KernelData.kernelH δ r z) ≤
      (2 : ℝ) ^ (sieveDimension ^ 5) :=
  (weightedPairNorm_l1_bound sieveDimension KernelData.kernelH_pos δ r hr (by positivity)
    (fun j ↦ sieve_weightedMellinNorm_l1_bound j r hr)).trans
    (tensor_budget sieveDimension Threshold.dimension_ge_26)

theorem frequencyWeight_ge_one (k r : ℕ) (s : Fin k → ℝ) : 1 ≤ frequencyWeight k r s :=
  Finset.one_le_prod₀ (fun i _ ↦ one_le_pow₀ (by linarith [abs_nonneg (s i)]))

theorem frequencyWeight_coord_le (k r : ℕ) (s : Fin k → ℝ) (i : Fin k) :
    (1 + |s i|) ^ r ≤ frequencyWeight k r s := by
  calc
    _ ≤ ∏ j : Fin k, max ((1 + |s j|) ^ r) 1 := Finset.le_prod_max_one (Finset.mem_univ i) _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      exact max_eq_left (one_le_pow₀ (by linarith [abs_nonneg (s j)]))

theorem frequencyWeight_add (k r q : ℕ) (s : Fin k → ℝ) :
    frequencyWeight k (r + q) s = frequencyWeight k r s * frequencyWeight k q s := by
  simp only [frequencyWeight, pow_add, Finset.prod_mul_distrib]

theorem weightedPairNorm_nonneg (k : ℕ) (h δ : ℝ) (r : ℕ) (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    0 ≤ weightedPairNorm k h δ r z :=
  mul_nonneg (weightedKernelNorm_nonneg _ _ _ _ _) (weightedKernelNorm_nonneg _ _ _ _ _)

theorem weightedPairNorm_add (k : ℕ) (h δ : ℝ) (r q : ℕ) (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    weightedPairNorm k h δ (r + q) z =
      weightedPairNorm k h δ r z * (frequencyWeight k q z.1 * frequencyWeight k q z.2) := by
  unfold weightedPairNorm weightedKernelNorm
  rw [frequencyWeight_add, frequencyWeight_add]
  ring

def highFrequencySet (k : ℕ) (H : ℝ) : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  {z | ∃ i, H < |z.1 i| ∨ H < |z.2 i|}

theorem measurableSet_highFrequencySet (k : ℕ) (H : ℝ) : MeasurableSet (highFrequencySet k H) := by
  unfold highFrequencySet
  simp_rw [ofPred_exists, ofPred_or]
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_lt measurable_const (by fun_prop)).union
    (measurableSet_lt measurable_const (by fun_prop))

theorem highFrequency_weight_le (k q : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {z : (Fin k → ℝ) × (Fin k → ℝ)} (hz : z ∈ highFrequencySet k H) :
    (1 + H) ^ q ≤ frequencyWeight k q z.1 * frequencyWeight k q z.2 := by
  obtain ⟨i, hi | hi⟩ := hz
  · calc
      _ ≤ (1 + |z.1 i|) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ frequencyWeight k q z.1 := frequencyWeight_coord_le k q z.1 i
      _ ≤ _ := le_mul_of_one_le_right (by unfold frequencyWeight; positivity) (frequencyWeight_ge_one _ _ _)
  · calc
      _ ≤ (1 + |z.2 i|) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ frequencyWeight k q z.2 := frequencyWeight_coord_le k q z.2 i
      _ ≤ _ := le_mul_of_one_le_left (by unfold frequencyWeight; positivity) (frequencyWeight_ge_one _ _ _)

theorem weightedPairNorm_tail_bound (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) (r q : ℕ)
    (hr : r + q + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1) {H : ℝ} (hH : 0 ≤ H) :
    (∫ z in highFrequencySet k H, weightedPairNorm k h δ r z) ≤
      ((1 + H) ^ q)⁻¹ * ∫ z, weightedPairNorm k h δ (r + q) z := by
  have hir := weightedPairNorm_integrable k hh δ r (by omega)
  have hiq := weightedPairNorm_integrable k hh δ (r + q) hr
  have hden : 0 < (1 + H) ^ q := pow_pos (by linarith) _
  calc
    _ ≤ ∫ z in highFrequencySet k H, ((1 + H) ^ q)⁻¹ * weightedPairNorm k h δ (r + q) z := by
      apply setIntegral_mono_on hir.integrableOn ((hiq.const_mul _).integrableOn) (measurableSet_highFrequencySet k H)
      intro z hz
      rw [mul_comm, ← div_eq_mul_inv]
      apply (le_div_iff₀ hden).mpr
      calc
        _ ≤ weightedPairNorm k h δ r z * (frequencyWeight k q z.1 * frequencyWeight k q z.2) :=
          mul_le_mul_of_nonneg_left (highFrequency_weight_le k q hH hz) (weightedPairNorm_nonneg _ _ _ _ _)
        _ = _ := (weightedPairNorm_add k h δ r q z).symm
    _ = ((1 + H) ^ q)⁻¹ * ∫ z in highFrequencySet k H, weightedPairNorm k h δ (r + q) z := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hiq (Eventually.of_forall (weightedPairNorm_nonneg _ _ _ _))) (inv_nonneg.mpr hden.le)

theorem sieve_weightedPairNorm_tail_bound (r q : ℕ) (hr : r + q + 2 ≤ KernelData.Integrals.kernelDerivativeOrder + 1)
    {H : ℝ} (hH : 0 ≤ H) :
    (∫ z in highFrequencySet sieveDimension H, weightedPairNorm sieveDimension KernelData.kernelH δ r z) ≤
      (2 : ℝ) ^ (sieveDimension ^ 5) / (1 + H) ^ q := by
  apply (weightedPairNorm_tail_bound sieveDimension KernelData.kernelH_pos δ r q hr hH).trans
  simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left
    (sieve_weightedPairNorm_l1_bound (r + q) hr) (by positivity : 0 ≤ ((1 + H) ^ q)⁻¹)

end

end Erdos287.ClassicalDI.Moments145.Analytic
