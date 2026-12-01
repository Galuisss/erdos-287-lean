import Erdos287.ClassicalDI.Selberg.RadialExclusion
import Erdos287.ClassicalDI.Selberg.FourierDetection
import Erdos287.MaassPoincare.Conjugation.Band

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe SpectralResolution
open MaassPoincare.Conjugation
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma surface_projection_commute {N : ℕ} (hN : 0 < N) (B C : Set ℝ)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN C hC u) =
      surfaceSpectralProjection hN C hC (surfaceSpectralProjection hN B hB u) := by
  change (surfaceSpectralProjection hN B hB*surfaceSpectralProjection hN C hC) u =
    (surfaceSpectralProjection hN C hC*surfaceSpectralProjection hN B hB) u
  rw [← surfaceSpectralProjection_inter,← surfaceSpectralProjection_inter]
  simp only [inter_comm]

lemma positive_radial_badBand_projection_zero_all_bands {N : ℕ} [NeZero N] (hN : 0 < N)
    (U : ℝ) {n : ℕ} (hn : 0 < n) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))=0 := by
  have hzero := positive_radial_badBand_projection_zero hN hn
  have hsub : Ioo (0 : ℝ) (3/16) ⊆ Icc (0 : ℝ) (3/16) := fun _ h => ⟨h.1.le,h.2.le⟩
  rcases le_total (3/16 : ℝ) U with hTU|hUT
  · have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) =>
        A (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')))
      (surfaceSpectralProjection_inter hN (Ioo 0 (3/16)) (Icc 0 (3/16)) measurableSet_Ioo measurableSet_Icc)
    simp only [inter_eq_left.mpr hsub,mul_apply_eq_comp,
      bandRadialCoefficient_nested hN hTU (n : ℤ) (by exact_mod_cast hn.ne'),hzero] at hh
    exact hh
  · rw [← bandRadialCoefficient_nested hN hUT (n : ℤ) (by exact_mod_cast hn.ne'),
      surface_projection_commute hN (Ioo 0 (3/16)) (Icc 0 U) measurableSet_Ioo measurableSet_Icc,
      hzero,map_zero]

lemma positive_integer_radial_badBand_projection_zero {N : ℕ} [NeZero N] (hN : 0 < N)
    (U : ℝ) (n : ℤ) (hn : 0 < n) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN U n hn.ne')=0 := by
  lift n to ℕ using hn.le
  exact positive_radial_badBand_projection_zero_all_bands hN U (by exact_mod_cast hn)

/-- Selberg's bad band vanishes on every original finite-band Fourier coefficient vector. -/
theorem bandRadialCoefficient_badBand_projection_eq_zero {N : ℕ} (hN : 0 < N)
    (U : ℝ) (n : ℤ) (hn : n≠0) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN U n hn)=0 := by
  letI : NeZero N := ⟨hN.ne'⟩
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have h := bandRadialCoefficient_conjugate hN U (-n) (neg_ne_zero.mpr hn)
    have h' : bandRadialCoefficient hN U n hn = conjugate (bandRadialCoefficient hN U (-n) (neg_ne_zero.mpr hn)) := by
      simpa only [neg_neg] using h
    rw [h',surfaceSpectralProjection_conjugate,
      positive_integer_radial_badBand_projection_zero hN U (-n) (neg_pos.mpr hneg)]
    exact conjugate_zero
  · exact positive_integer_radial_badBand_projection_zero hN U n hpos

/-- The actual original positive Laplacian eigenvalues of `Γ₀(N)` satisfy Selberg's bound. -/
theorem surface_eigengraph_selberg {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp ℂ 2 (quotientArea N)) (hu : u≠0)
    (hg : (u,(lam : ℂ) • u)∈(surfaceLaplacian hN).graph) : 3/16 ≤ lam := by
  by_contra h
  apply hu
  exact bad_eigengraph_eq_zero_of_radial hN ⟨hlam,lt_of_not_ge h⟩ u hg
    (fun n hn => bandRadialCoefficient_badBand_projection_eq_zero hN (3/16) n hn)

/-- The complete original PVM, including every residual atom, has no spectrum in `(0,3/16)`. -/
theorem surface_badBand_projection_eq_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo u=0 := by
  apply projection_zero_of_atoms hN (by norm_num : (0 : ℝ) ≤ 3/16) (by norm_num : (3/16 : ℝ) < 1/4)
    _ measurableSet_Ioo (fun _ he => ⟨he.1.le,he.2.le⟩) u
  intro lam hlam
  by_contra hu
  have h := surface_eigengraph_selberg hN hlam.1 _ hu
    (SpectralGap.surfaceSpectralProjection_singleton_graph hN lam u)
  linarith [hlam.2]

lemma surfaceMeasure_null_of_projection_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (B : Set ℝ) (hB : MeasurableSet B)
    (hu : surfaceSpectralProjection hN B hB u=0) : surfaceSpectralMeasure hN u B=0 := by
  have hh := surfaceSpectralProjection_inner hN B hB u
  rw [hu,inner_zero_right] at hh
  have hr : (surfaceSpectralMeasure hN u).real B=0 := Complex.ofReal_injective hh.symm
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hr

lemma bandCoefficientVector_zero_atom {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n∈I,n≠0) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0) (bandCoefficientVector hN U I a hn0)=0 := by
  simp only [bandCoefficientVector,map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro n hn
  rw [TauCetiPort.Smooth.zero_projection_bandRadialCoefficient,smul_zero]

/-- Uniform Selberg support for every actual finite Fourier column in the original surface PVM. -/
theorem bandCoefficientVector_surface_selberg_support {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n∈I,n≠0) :
    ∀ᵐ e ∂surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0), e∈Icc (3/16) T := by
  let z := bandCoefficientVector hN T I a hn0
  have hzero : ∀ᵐ e ∂surfaceSpectralMeasure hN z, e∉({0} : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using surfaceMeasure_null_of_projection_zero hN z {0}
      (measurableSet_singleton 0) (bandCoefficientVector_zero_atom hN T I a hn0)
  have hbad : ∀ᵐ e ∂surfaceSpectralMeasure hN z, e∉Ioo (0 : ℝ) (3/16) := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using surfaceMeasure_null_of_projection_zero hN z _ measurableSet_Ioo
      (surface_badBand_projection_eq_zero hN z)
  have hband := surfaceSpectralMeasure_fixed_projection_ae hN (Icc 0 T) measurableSet_Icc z
    (bandCoefficientVector_projection hN T I a hn0)
  filter_upwards [hzero,hbad,hband] with e he hgap heT
  have he0 : e≠0 := by simpa only [mem_singleton_iff] using he
  have hep : 0 < e := lt_of_le_of_ne heT.1 (Ne.symm he0)
  exact ⟨le_of_not_gt (fun h => hgap ⟨hep,h⟩),heT.2⟩

/-- The actual bounded-band scalar spectral measure inherits the proved Selberg support. -/
theorem bandCoefficientVector_selberg_support {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n∈I,n≠0) :
    ∀ᵐ e : spectrum ℝ (bandLaplacian hN T) ∂scalarMeasure (bandLaplacian hN T)
      (bandLaplacian_isSelfAdjoint hN T) (bandCoefficientVector hN T I a hn0), (e : ℝ)∈Icc (3/16) T := by
  have hs : ∀ᵐ e ∂realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandCoefficientVector hN T I a hn0), e∈Icc (3/16) T := by
    have he : realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandCoefficientVector hN T I a hn0) =
        surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0) :=
      surface_band_realScalarMeasure hN T _ (bandCoefficientVector_projection hN T I a hn0)
        (bandLaplacian_isSelfAdjoint hN T)
    rw [he]
    exact bandCoefficientVector_surface_selberg_support hN T I a hn0
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hs

end
end Erdos287.ClassicalDI.Selberg
