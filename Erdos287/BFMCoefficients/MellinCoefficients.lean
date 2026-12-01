import Erdos287.BFMCoefficients.Inversion
import Erdos287.BFMCoefficients.NumericalBudget

namespace Erdos287.BFMCoefficients

noncomputable section

open MeasureTheory Set Filter KernelIntegrals
open scoped BigOperators

local instance (α : Type*) : DecidableEq α := Classical.decEq α
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def kernelMellinIntegrand (k : ℕ) (h δ : ℝ) (t s : Fin k → ℝ) : ℂ :=
  ∑ j : Fin k → Fin k,
    if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then tensorMellinIntegrand h j t s else 0

theorem kernelMellinIntegrand_integrable (k : ℕ) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) (t : Fin k → ℝ) : Integrable (kernelMellinIntegrand k h δ t) := by
  unfold kernelMellinIntegrand
  apply integrable_finsetSum
  intro j _
  split_ifs
  · exact tensorMellinIntegrand_integrable hh j t
  · exact integrable_zero _ ℂ _

theorem primitiveKernel_mellin_inverse (k : ℕ) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) (t : Fin k → ℝ) :
    (primitiveKernel k h δ t : ℂ) = ∫ s, kernelMellinIntegrand k h δ t s := by
  unfold kernelMellinIntegrand
  rw [integral_finsetSum]
  · unfold primitiveKernel
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · exact primitiveTensor_mellin_inverse hh j t
    · simp
  · intro j _
    split_ifs
    · exact tensorMellinIntegrand_integrable hh j t
    · exact integrable_zero _ ℂ _

def kernelMellinDensity (k : ℕ) (h δ : ℝ) (s : Fin k → ℝ) : ℂ :=
  ∑ j : Fin k → Fin k,
    if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then ∏ i, mellinDensity h (j i) (s i) else 0

theorem kernelMellinDensity_integrable (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    Integrable (kernelMellinDensity k h δ) := by
  unfold kernelMellinDensity
  apply integrable_finsetSum
  intro j _
  split_ifs
  · exact Integrable.fintype_prod fun i ↦ mellinDensity_integrable hh (j i)
  · exact integrable_zero _ ℂ _

theorem kernelMellinIntegrand_factor (k : ℕ) (h δ : ℝ) (t s : Fin k → ℝ) :
    kernelMellinIntegrand k h δ t s =
      kernelMellinDensity k h δ s * ∏ i, mellinExponential (t i) (s i) := by
  unfold kernelMellinIntegrand kernelMellinDensity
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · exact Finset.prod_mul_distrib
  · simp

def divisorMellinFactor {k : ℕ} (N : ℝ) (d : Fin k → ℕ) (s : Fin k → ℝ) : ℂ :=
  ∏ i, (ArithmeticFunction.moebius (d i) : ℂ) *
    mellinExponential (Real.log (d i) / Real.log N) (s i)

def mellinShift (N s : ℝ) : ℂ := (1 + (s : ℂ) * Complex.I) / (Real.log N : ℂ)

@[simp] theorem mellinShift_re (N s : ℝ) : (mellinShift N s).re = (Real.log N)⁻¹ := by
  simp only [mellinShift, div_eq_mul_inv]
  by_cases hz : Real.log N = 0
  · simp [hz]
  · simp [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]

theorem mellinShift_re_pos {N : ℝ} (hN : 1 < N) (s : ℝ) : 0 < (mellinShift N s).re := by
  rw [mellinShift_re]
  exact inv_pos.mpr (Real.log_pos hN)

theorem mellinShift_norm_le {N : ℝ} (hN : 1 < N) (s : ℝ) :
    ‖mellinShift N s‖ ≤ (1 + |s|) / Real.log N := by
  rw [mellinShift, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.log_pos hN).le]
  apply div_le_div_of_nonneg_right _ (Real.log_pos hN).le
  simpa using norm_add_le (1 : ℂ) ((s : ℂ) * Complex.I)

theorem mellinExponential_log_eq_cpow {d : ℕ} (hd : 0 < d) (N s : ℝ) :
    mellinExponential (Real.log d / Real.log N) s = (d : ℂ) ^ (-mellinShift N s) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hlog : Complex.log (d : ℂ) = (Real.log (d : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg d)).symm
  rw [Complex.cpow_def_of_ne_zero hdC, hlog]
  unfold mellinExponential mellinShift
  congr 1
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem divisorMellinFactor_eq_cpow {k : ℕ} (N : ℝ) (d : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (s : Fin k → ℝ) :
    divisorMellinFactor N d s =
      ∏ i, (ArithmeticFunction.moebius (d i) : ℂ) * (d i : ℂ) ^ (-mellinShift N (s i)) := by
  unfold divisorMellinFactor
  apply Finset.prod_congr rfl
  intro i _
  rw [mellinExponential_log_eq_cpow (hd i)]

def coefficientMellinIntegrand (k : ℕ) (h δ N : ℝ) (d : Fin k → ℕ)
    (s : Fin k → ℝ) : ℂ := kernelMellinDensity k h δ s * divisorMellinFactor N d s

theorem coefficientMellinIntegrand_eq (k : ℕ) (h δ N : ℝ) (d : Fin k → ℕ)
    (s : Fin k → ℝ) :
    coefficientMellinIntegrand k h δ N d s =
      (∏ i, (ArithmeticFunction.moebius (d i) : ℂ)) *
        kernelMellinIntegrand k h δ (fun i ↦ Real.log (d i) / Real.log N) s := by
  rw [coefficientMellinIntegrand, divisorMellinFactor, Finset.prod_mul_distrib,
    kernelMellinIntegrand_factor]
  ring

theorem coefficientMellinIntegrand_integrable (k : ℕ) {h : ℝ} (hh : 0 < h)
    (δ N : ℝ) (d : Fin k → ℕ) : Integrable (coefficientMellinIntegrand k h δ N d) := by
  have heq : coefficientMellinIntegrand k h δ N d = fun s ↦
      (∏ i, (ArithmeticFunction.moebius (d i) : ℂ)) *
        kernelMellinIntegrand k h δ (fun i ↦ Real.log (d i) / Real.log N) s :=
    funext fun s ↦ coefficientMellinIntegrand_eq k h δ N d s
  rw [heq]
  exact (kernelMellinIntegrand_integrable k hh δ _).const_mul _

theorem coefficient_mellin_inverse (k : ℕ) {h : ℝ} (hh : 0 < h)
    (δ N : ℝ) (d : Fin k → ℕ) :
    (coefficient k h δ N d : ℂ) = ∫ s, coefficientMellinIntegrand k h δ N d s := by
  simp_rw [coefficientMellinIntegrand_eq]
  rw [integral_const_mul, ← primitiveKernel_mellin_inverse k hh]
  simp [coefficient]

def pairMellinIntegrand (k : ℕ) (h δ N : ℝ) (d e : Fin k → ℕ)
    (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  coefficientMellinIntegrand k h δ N d z.1 * coefficientMellinIntegrand k h δ N e z.2

theorem pairMellinIntegrand_integrable (k : ℕ) {h : ℝ} (hh : 0 < h)
    (δ N : ℝ) (d e : Fin k → ℕ) : Integrable (pairMellinIntegrand k h δ N d e) :=
  (coefficientMellinIntegrand_integrable k hh δ N d).mul_prod
    (coefficientMellinIntegrand_integrable k hh δ N e)

theorem coefficient_pair_mellin_inverse (k : ℕ) {h : ℝ} (hh : 0 < h)
    (δ N : ℝ) (d e : Fin k → ℕ) :
    ((coefficient k h δ N d * coefficient k h δ N e : ℝ) : ℂ) =
      ∫ z, pairMellinIntegrand k h δ N d e z := by
  calc
    _ = (coefficient k h δ N d : ℂ) * (coefficient k h δ N e : ℂ) := Complex.ofReal_mul _ _
    _ = (∫ s, coefficientMellinIntegrand k h δ N d s) *
        (∫ s, coefficientMellinIntegrand k h δ N e s) := by
      rw [← coefficient_mellin_inverse k hh δ N d, ← coefficient_mellin_inverse k hh δ N e]
    _ = ∫ z, pairMellinIntegrand k h δ N d e z :=
      (integral_prod_mul (coefficientMellinIntegrand k h δ N d)
        (coefficientMellinIntegrand k h δ N e)).symm

theorem finite_divisorPair_mellin_inverse (k : ℕ) {h : ℝ} (hh : 0 < h)
    (δ N : ℝ) (S T : Finset (Fin k → ℕ)) (r : (Fin k → ℕ) → (Fin k → ℕ) → ℝ) :
    ((∑ d ∈ S, ∑ e ∈ T, coefficient k h δ N d * coefficient k h δ N e * r d e : ℝ) : ℂ) =
      ∫ z, ∑ d ∈ S, ∑ e ∈ T, (r d e : ℂ) * pairMellinIntegrand k h δ N d e z := by
  rw [integral_finsetSum]
  · push_cast
    apply Finset.sum_congr rfl
    intro d _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro e _
      rw [integral_const_mul, ← coefficient_pair_mellin_inverse k hh]
      push_cast
      ring
    · intro e _
      exact (pairMellinIntegrand_integrable k hh δ N d e).const_mul _
  · intro d _
    exact integrable_finsetSum T fun e _ ↦
      (pairMellinIntegrand_integrable k hh δ N d e).const_mul _

theorem finite_divisorPair_mellin_factorization (k : ℕ) {h : ℝ} (hh : 0 < h)
    (δ N : ℝ) (S T : Finset (Fin k → ℕ)) (r : (Fin k → ℕ) → (Fin k → ℕ) → ℝ) :
    ((∑ d ∈ S, ∑ e ∈ T, coefficient k h δ N d * coefficient k h δ N e * r d e : ℝ) : ℂ) =
      ∫ z : (Fin k → ℝ) × (Fin k → ℝ),
        (kernelMellinDensity k h δ z.1 * kernelMellinDensity k h δ z.2) *
          ∑ d ∈ S, ∑ e ∈ T, (r d e : ℂ) * divisorMellinFactor N d z.1 *
            divisorMellinFactor N e z.2 := by
  rw [finite_divisorPair_mellin_inverse k hh δ N S T r]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold pairMellinIntegrand coefficientMellinIntegrand
  ring

theorem coefficients_pair_mellin_factorization (k : ℕ) {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    (r : (Fin k → ℕ) → (Fin k → ℕ) → ℝ) :
    let lam := coefficients k h δ N hh hN
    ((∑ d ∈ lam.support, ∑ e ∈ lam.support, lam d * lam e * r d e : ℝ) : ℂ) =
      ∫ z : (Fin k → ℝ) × (Fin k → ℝ),
        (kernelMellinDensity k h δ z.1 * kernelMellinDensity k h δ z.2) *
          ∑ d ∈ lam.support, ∑ e ∈ lam.support, (r d e : ℂ) * divisorMellinFactor N d z.1 *
            divisorMellinFactor N e z.2 :=
  finite_divisorPair_mellin_factorization k hh δ N _ _ r

attribute [local irreducible] sieveDimension

theorem sieve_mellinDensity_decay (j : Fin sieveDimension) (s : ℝ) :
    ‖mellinDensity sieveKernelH j s‖ ≤
      (2 : ℝ) ^ (sieveDimension ^ 3) / (1 + |s|) ^ kernelDerivativeOrder := by
  simpa only [mellinDensity, abs_neg] using sieve_mellinCoefficient_decay j (-s)

theorem sieve_mellinDensity_l1_bound (j : Fin sieveDimension) :
    (∫ s, ‖mellinDensity sieveKernelH j s‖) ≤ (2 : ℝ) ^ (sieveDimension ^ 3) := by
  change (∫ s, (fun s ↦ ‖mellinCoefficient sieveKernelH j s‖) (-s)) ≤ _
  rw [integral_neg_eq_self (fun s ↦ ‖mellinCoefficient sieveKernelH j s‖) volume]
  exact sieve_mellinCoefficient_l1_bound j

end

end Erdos287.BFMCoefficients
