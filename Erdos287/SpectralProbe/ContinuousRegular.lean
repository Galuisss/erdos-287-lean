import Erdos287.SpectralProbe.ContinuousFixed
import Erdos287.SpectralProbe.ContinuousPartition

/-! The complete regular-spectrum fixed-level sieve for the actual surface PVM. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000

def regularSpectralBand (T : ℝ) : Set ℝ := Icc (1 / 4) (1 / 4 + T ^ 2)

lemma measurableSet_regularSpectralBand (T : ℝ) : MeasurableSet (regularSpectralBand T) := measurableSet_Icc

lemma regularSpectralBand_subset_band (T : ℝ) : regularSpectralBand T ⊆ Icc 0 (1 / 4 + T ^ 2) := by
  intro r hr
  exact ⟨by linarith [hr.1], hr.2⟩

def lowFrequencyRegion : Set ℝ := {r | Real.sqrt (r - 1 / 4) ≤ 10}
def highFrequencyRegion (j : ℕ) : Set ℝ :=
  {r | 10 < Real.sqrt (r - 1 / 4) ∧ (j : ℝ) ≤ Real.sqrt (r - 1 / 4) ∧ Real.sqrt (r - 1 / 4) < j + 1}

lemma measurableSet_lowFrequencyRegion : MeasurableSet lowFrequencyRegion :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma measurableSet_highFrequencyRegion (j : ℕ) : MeasurableSet (highFrequencyRegion j) := by
  have hc : Continuous (fun r : ℝ => Real.sqrt (r - 1 / 4)) := by fun_prop
  exact (isOpen_lt continuous_const hc).measurableSet.inter
    ((isClosed_le continuous_const hc).measurableSet.inter (isOpen_lt hc continuous_const).measurableSet)

lemma surfaceBand_realProjection_subband_inter {N : ℕ} (hN : 0 < N) (U : ℝ)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) (hCU : C ⊆ Icc 0 U)
    (u : Lp ℂ 2 (quotientArea N)) :
    realProjection (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) B hB
      (surfaceSpectralProjection hN C hC u) = surfaceSpectralProjection hN (C ∩ B) (hC.inter hB) u := by
  have he : realProjection (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) B hB
      (surfaceSpectralProjection hN C hC u) =
        surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN C hC u) :=
    surfaceBand_realProjection_eq hN U (bandLaplacian_isSelfAdjoint hN U) B hB _
      (surfaceSubband_fixed_band hN U C hC hCU u)
  rw [he]
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceSpectralProjection_inter hN B C hB hC).symm
  simpa only [inter_comm, mul_apply_eq_comp] using hh

theorem fixed_regular_spectral_large_sieve {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 1 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, regularSpectralWeight (bandLaplacian hN (1 / 4 + T ^ 2)) r
      ∂scalarMeasure (bandLaplacian hN (1 / 4 + T ^ 2)) (bandLaplacian_isSelfAdjoint hN (1 / 4 + T ^ 2))
        (subbandCoefficientVector hN (1 / 4 + T ^ 2) (regularSpectralBand T)
          (measurableSet_regularSpectralBand T) I a hn0)) ≤
      Real.exp 300000 * (1 + T) ^ 2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let U : ℝ := 1 / 4 + T ^ 2
  let B := regularSpectralBand T
  have hB : MeasurableSet B := measurableSet_regularSpectralBand T
  have hBU : B ⊆ Icc 0 U := regularSpectralBand_subset_band T
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let v := subbandCoefficientVector hN U B hB I a hn0
  let E : ℝ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hT0 : 0 ≤ T := by linarith
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v
    (surfaceSubband_fixed_band hN U B hB hBU _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hrange : ∀ᵐ r ∂scalarMeasure M hM v, Real.sqrt (r.val - 1 / 4) ≤ T := by
    filter_upwards [hmem] with r hr
    have hu : r.val - 1 / 4 ≤ T ^ 2 := by have hh := hr.2; change r.val ≤ 1 / 4 + T ^ 2 at hh; linarith
    exact (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq hT0)
  have hlow : (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM
      (spectralProjection M hM (lowFrequencySet M) (measurableSet_lowFrequencySet M) v)) ≤ Real.exp 300000 * E := by
    have hvec : spectralProjection M hM (lowFrequencySet M) (measurableSet_lowFrequencySet M) v =
        subbandCoefficientVector hN U (B ∩ lowFrequencyRegion) (hB.inter measurableSet_lowFrequencyRegion) I a hn0 :=
      surfaceBand_realProjection_subband_inter hN U lowFrequencyRegion B measurableSet_lowFrequencyRegion hB hBU _
    rw [hvec]
    have hh := fixed_continuous_low_large_sieve hN U (B ∩ lowFrequencyRegion)
      (hB.inter measurableSet_lowFrequencyRegion) (fun r hr => hBU hr.1) (fun r hr => hr.1.1)
      I a hP hn0 hnP (fun r hr => hr.2)
    simpa only [E, mul_assoc] using hh
  have hhigh (j : ℕ) (_hj : j ∈ Finset.range (Nat.floor T + 1)) :
      (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM
        (spectralProjection M hM (highFrequencySet M j) (measurableSet_highFrequencySet M j) v)) ≤
          1000000 * (1 + ((j : ℝ) + 1 / 2)) * E := by
    have hvec : spectralProjection M hM (highFrequencySet M j) (measurableSet_highFrequencySet M j) v =
        subbandCoefficientVector hN U (B ∩ highFrequencyRegion j)
          (hB.inter (measurableSet_highFrequencyRegion j)) I a hn0 :=
      surfaceBand_realProjection_subband_inter hN U (highFrequencyRegion j) B
        (measurableSet_highFrequencyRegion j) hB hBU _
    rw [hvec]
    have hh := fixed_continuous_unit_high_large_sieve hN U (B ∩ highFrequencyRegion j)
      (hB.inter (measurableSet_highFrequencyRegion j)) (fun r hr => hBU hr.1) (fun r hr => hr.1.1)
      I a hP hn0 hnP (show 0 ≤ (j : ℝ) + 1 / 2 by positivity) (fun r hr => by
        refine ⟨hr.2.1.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith [hr.2.2.1, hr.2.2.2])
    simpa only [E, mul_assoc] using hh
  have hh := continuous_regular_bound_of_windows M hM v hT hE hrange hlow hhigh
  simpa only [E, mul_assoc] using hh

end

end Erdos287.SpectralProbe
