import Erdos287.SpectralKernel.Decay
import Erdos287.TauCetiPort.Smooth.Phase
import Erdos287.TauCetiPort.Smooth.FrequencyEnvelope
import Erdos287.TauCetiPort.Smooth.ProductJets
import Erdos287.TauCetiPort.Smooth.DominatedIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

/-- The genuine Fourier--K integral before integration in the positive real parameter. -/
def fourierKernelIntegrand (ρ : ℤ → ℂ) (r : ℝ) (p : ℤ × ℝ) (z : ℂ) : ℂ :=
  (ρ p.1 * (Real.cosh (r * p.2) : ℂ)) • Complex.exp (decayPhase p.1 p.2 z)

lemma fourierKernelIntegrand_contDiff (ρ : ℤ → ℂ) (r : ℝ) (p : ℤ × ℝ) :
    ContDiff ℝ ∞ (fourierKernelIntegrand ρ r p) := by
  exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp (decayPhase p.1 p.2).contDiff).const_smul _

lemma cosh_pow_mul_cosh_le (r : ℝ) {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    Real.cosh v ^ k * Real.cosh (r * v) ≤ Real.cosh ((|r| + (k : ℝ)) * v) := by
  have he : Real.cosh (r * v) = Real.cosh (|r| * v) := by
    rw [← Real.cosh_abs (r * v), abs_mul, abs_of_nonneg hv]
  induction k with
  | zero => simp [he]
  | succ k ih =>
    calc
      _ = Real.cosh v * (Real.cosh v ^ k * Real.cosh (r * v)) := by rw [pow_succ]; ring
      _ ≤ Real.cosh v * Real.cosh ((|r| + (k : ℝ)) * v) :=
        mul_le_mul_of_nonneg_left ih (Real.cosh_pos _).le
      _ ≤ Real.cosh (v + (|r| + (k : ℝ)) * v) :=
        SpectralKernel.cosh_mul_le_cosh_add hv (by positivity)
      _ = _ := by congr 1; push_cast; ring

/-- A separable local envelope for every spatial derivative of the Fourier--K integrand. -/
def kernelJetEnvelope (C r b : ℝ) (k : ℕ) (p : ℤ × ℝ) : ℝ :=
  (C * (4 * Real.pi) ^ k) *
    ((1 + (p.1.natAbs : ℝ)) ^ (k + 1) * Real.exp (-(Real.pi * b) * (p.1.natAbs : ℝ))) *
      SpectralKernel.integrand (|r| + (k : ℝ)) (Real.pi * b) p.2

lemma kernelJetEnvelope_integrable (C r : ℝ) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (kernelJetEnvelope C r b k)
      ((Measure.count : Measure ℤ).prod (volume.restrict (Ici (0 : ℝ)))) := by
  have hn : Integrable (fun n : ℤ => (1 + (n.natAbs : ℝ)) ^ (k + 1) *
      Real.exp (-(Real.pi * b) * (n.natAbs : ℝ))) Measure.count := by
    rw [integrable_count_iff]
    apply (summable_frequencyEnvelope (k + 1) (mul_pos Real.pi_pos hb)).congr
    intro n
    exact (Real.norm_of_nonneg (by positivity)).symm

  exact (hn.const_mul (C * (4 * Real.pi) ^ k)).mul_prod
    (SpectralKernel.integrable_integrand _ (mul_pos Real.pi_pos hb))

set_option maxHeartbeats 600000 in
/-- Polynomial Fourier coefficients give an integrable bound at every spatial derivative order. -/
theorem fourierKernelIntegrand_jet_le {ρ : ℤ → ℂ} {C r b : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (hb : 0 < b) (k : ℕ) {p : ℤ × ℝ} (hv : 0 ≤ p.2) {z : ℂ} (hz : b ≤ z.im) :
    ‖iteratedFDeriv ℝ k (fourierKernelIntegrand ρ r p) z‖ ≤ kernelJetEnvelope C r b k p := by
  obtain ⟨n, v⟩ := p
  dsimp only at hv
  have hexp : ContDiff ℝ ∞ (fun z => Complex.exp (decayPhase n v z)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (decayPhase n v).contDiff
  change ‖iteratedFDeriv ℝ k
    (fun z : ℂ => (ρ n * (Real.cosh (r * v) : ℂ)) • Complex.exp (decayPhase n v z)) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
    ((hexp.of_le (by exact_mod_cast le_top)).contDiffAt), norm_smul]
  by_cases hn : n = 0
  · subst n
    simp only [hρ0, zero_mul, norm_zero, zero_mul]
    unfold kernelJetEnvelope SpectralKernel.integrand
    positivity
  have hm : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) ≤ n.natAbs := Nat.cast_nonneg _
  have hc := Real.one_le_cosh v
  have hsplit : -(2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im) ≤
      -(Real.pi * b) * (n.natAbs : ℝ) + -(Real.pi * b) * Real.cosh v := by
    have h1 := mul_le_mul_of_nonneg_left hc hm0
    have h2 := mul_le_mul_of_nonneg_right hm (Real.cosh_pos v).le
    have h3 := mul_le_mul_of_nonneg_left hz
      (by positivity : 0 ≤ 2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v)
    nlinarith [mul_nonneg (mul_pos Real.pi_pos hb).le (by linarith :
      0 ≤ 2 * (n.natAbs : ℝ) * Real.cosh v - (n.natAbs : ℝ) - Real.cosh v)]
  have he : Real.exp (-(2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im)) ≤
      Real.exp (-(Real.pi * b) * (n.natAbs : ℝ)) * Real.exp (-(Real.pi * b) * Real.cosh v) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hsplit
  have hd := (norm_iteratedFDeriv_cexp_comp_le (decayPhase n v) k z).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (decayPhase_norm_le n v) k)
      (norm_nonneg _))
  rw [norm_exp_decayPhase] at hd
  have hnorm : ‖ρ n * (Real.cosh (r * v) : ℂ)‖ = ‖ρ n‖ * Real.cosh (r * v) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  rw [hnorm]
  have hpow := pow_le_pow_left₀ hm0 (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) k
  have hcosh := cosh_pow_mul_cosh_le r hv k
  have hh := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ‖ρ n‖ * Real.cosh (r * v))
  calc
    _ ≤ (‖ρ n‖ * Real.cosh (r * v)) *
        (Real.exp (-(2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im)) *
          (4 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) ^ k) := hh
    _ ≤ (C * (1 + (n.natAbs : ℝ)) * Real.cosh (r * v)) *
        ((Real.exp (-(Real.pi * b) * (n.natAbs : ℝ)) *
          Real.exp (-(Real.pi * b) * Real.cosh v)) *
            (4 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) ^ k) := by
      gcongr
      · exact hρ n
    _ = (C * (4 * Real.pi) ^ k) *
        ((1 + (n.natAbs : ℝ)) * (n.natAbs : ℝ) ^ k *
          Real.exp (-(Real.pi * b) * (n.natAbs : ℝ))) *
            (Real.exp (-(Real.pi * b) * Real.cosh v) *
              (Real.cosh v ^ k * Real.cosh (r * v))) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (C * (4 * Real.pi) ^ k) *
        ((1 + (n.natAbs : ℝ)) * (1 + (n.natAbs : ℝ)) ^ k *
          Real.exp (-(Real.pi * b) * (n.natAbs : ℝ))) *
            (Real.exp (-(Real.pi * b) * Real.cosh v) *
              Real.cosh ((|r| + (k : ℝ)) * v)) := by gcongr
    _ = _ := by unfold kernelJetEnvelope SpectralKernel.integrand; rw [pow_succ]; ring

end

end Erdos287.TauCetiPort.Smooth
