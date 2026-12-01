import Erdos287.KuznetsovRadial.SameSignSourceSpectralCutoff
import Erdos287.TauCetiPort.Smooth.InverseMoment.FullRadial
import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.RadialAtoms
import Erdos287.SpectralProbe.CuspBandMeasure
import Erdos287.SpectralProbe.BandCoefficient

/-! The full positive-spectrum source-cutoff limit for actual finite Fourier columns at both cusps. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution SpectralProbe MaassPoincare BesselTransform
open scoped Topology NNReal

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma inverseMoment_positive_sum (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {ι : Type*} (I : Finset ι) (f : ι → H)
    (hf : ∀ i ∈ I, Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM (f i)) ∧
      ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM (f i), 0 < (t : ℝ)) :
    Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM (∑ i ∈ I, f i)) ∧
      ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM (∑ i ∈ I, f i), 0 < (t : ℝ) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hz : scalarMeasure M hM (0 : H) = 0 := by
      simpa only [zero_smul, nnnorm_zero, zero_pow (by decide : 2 ≠ 0)] using
        scalarMeasure_smul M hM 0 (0 : H)
    simp [hz]
  | @insert i I hi ih =>
    have h₁ := hf i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    have hm := scalarMeasure_add_le M hM (f i) (∑ j ∈ I, f j)
    exact ⟨(h₁.1.add_measure h₂.1).smul_measure_nnreal.mono_measure hm,
      (Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨h₁.2, h₂.2⟩) (2 : ℝ≥0)).filter_mono (ae_mono hm)⟩

end Generic

lemma bandRadialCoefficient_scalar_inverse_moment {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (n : ℤ) (hn : n ≠ 0) :
    Integrable (fun t : spectrum ℝ (bandLaplacian hN T) => (t : ℝ)⁻¹)
      (scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T n hn)) := by
  have hi := TauCetiPort.Smooth.bandRadialCoefficient_inverse_moment hN hT n hn
  exact (integrable_map_measure hi.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hi

lemma bandRadialCoefficient_scalar_positive {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    ∀ᵐ t : spectrum ℝ (bandLaplacian hN T)
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T n hn), 0 < (t : ℝ) := by
  have hz : ∀ᵐ t : ℝ ∂realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandRadialCoefficient hN T n hn), t ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_eq_eq_singleton] using
      TauCetiPort.Smooth.bandRadialCoefficient_zero_realScalarMeasure hN T n hn
  have hpos : ∀ᵐ t : ℝ ∂realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandRadialCoefficient hN T n hn), 0 ≤ t := by
    simp only [bandLaplacian]
    rw [surface_band_realScalarMeasure hN T _ (bandRadialCoefficient_projection hN T n hn)]
    exact surfaceSpectralMeasure_ae_nonnegative hN _
  have hh : ∀ᵐ t : ℝ ∂realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandRadialCoefficient hN T n hn), 0 < t := by
    filter_upwards [hpos, hz] with t ht hn
    exact lt_of_le_of_ne ht (Ne.symm hn)
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hh

/-- Every original finite column pays its true inverse spectral moment and has strictly positive spectral support. -/
theorem bandCoefficientVector_inverseMoment_positive {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    Integrable (fun t : spectrum ℝ (bandLaplacian hN T) => (t : ℝ)⁻¹)
      (scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandCoefficientVector hN T I a hn0)) ∧
      ∀ᵐ t : spectrum ℝ (bandLaplacian hN T)
        ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
          (bandCoefficientVector hN T I a hn0), 0 < (t : ℝ) := by
  classical
  unfold bandCoefficientVector
  apply inverseMoment_positive_sum
  intro n _
  rw [scalarMeasure_smul]
  exact ⟨(bandRadialCoefficient_scalar_inverse_moment hN hT n (hn0 n n.property)).smul_measure_nnreal,
    Measure.ae_smul_measure (bandRadialCoefficient_scalar_positive hN T n (hn0 n n.property)) _⟩

/-- Actual finite Fourier columns recover the genuine complete positive-spectrum matrix integral. -/
theorem sameSignSource_band_columns_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) :
    Tendsto (fun R : ℝ => inner ℂ (bandCoefficientVector hN T I a hn0)
      (complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (diTestProfile (operatorCoordinate (bandLaplacian hN T)) (cutoffVolterraSource g hY R))
          (bandCoefficientVector hN T J b hm0))) atTop
      (𝓝 (spectrumMatrixSpectralIntegral (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
        (bandCoefficientVector hN T I a hn0) (bandCoefficientVector hN T J b hm0))) := by
  have h₁ := bandCoefficientVector_inverseMoment_positive hN hT I a hn0
  have h₂ := bandCoefficientVector_inverseMoment_positive hN hT J b hm0
  exact sameSignSource_cutoff_matrix_tendsto _ _ g hY _ _ h₁.1 h₂.1 h₁.2 h₂.2

/-- The same complete positive-spectrum limit at the normalized second cusp. -/
theorem sameSignSource_mixed_band_columns_tendsto {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) {T : ℝ} (hT : 0 ≤ T) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) :
    Tendsto (fun R : ℝ => inner ℂ (CuspTransport.unitary w hu
      (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T))
          (cutoffVolterraSource g hY R)) (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0))) atTop
      (𝓝 (spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
        (CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0))
        (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0))) := by
  have h₁ := bandCoefficientVector_inverseMoment_positive (Nat.mul_pos hu hv) hT I a hn0
  have h₂ := bandCoefficientVector_inverseMoment_positive (Nat.mul_pos hu hv) hT J b hm0
  have hm := band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
    _ (bandCoefficientVector_projection (Nat.mul_pos hu hv) T I a hn0)
  change scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T) _
      (CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0)) =
    scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T) _
      (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0) at hm
  apply sameSignSource_cutoff_matrix_tendsto
  · rw [hm]
    exact h₁.1
  · exact h₂.1
  · rw [hm]
    exact h₁.2
  · exact h₂.2

end

end Erdos287.KuznetsovRadial
