import Erdos287.SpectralGap.FullBand.SpectralAction
import Erdos287.SpectralProbe.SurfaceMeasure
import Erdos287.ClassicalDI.Bessel.FixedExceptional
import Erdos287.KuznetsovRadial.SameSignPositiveMultiplier

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
open SpectralGap.FullBand BesselTransform
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev BadIndex {N : ℕ} (hN : 0 < N) :=
  Fin (Module.finrank ℂ (SmallBandCompactness.surfaceBandSpace hN (3/16)))

def badEigenvalue {N : ℕ} (hN : 0 < N) (i : BadIndex hN) : ℝ :=
  eigenvalues hN (by norm_num : (0 : ℝ) ≤ 3/16) (by norm_num : (3/16 : ℝ) < 1/4) i

def badEigenvalueSet {N : ℕ} (hN : 0 < N) : Finset ℝ := Finset.univ.image (badEigenvalue hN)

lemma badEigenvalue_mem {N : ℕ} (hN : 0 < N) (i : BadIndex hN) :
    badEigenvalue hN i ∈ Icc (0 : ℝ) (3/16) :=
  eigenvalues_mem_Icc hN (by norm_num) (by norm_num) i

lemma badPacket_spectral_projection {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (badEigenvalueSet hN : Set ℝ) (Finset.measurableSet _)
      (surfaceSpectralProjection hN (Icc 0 (3/16)) measurableSet_Icc u) =
      surfaceSpectralProjection hN (Icc 0 (3/16)) measurableSet_Icc u := by
  rw [finite_expansion hN (by norm_num) (by norm_num),map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,projection_eigengraph hN (badEigenvalue_mem hN i).1 _
    (eigenbasis_graph hN (by norm_num) (by norm_num) i)]
  have hm : badEigenvalue hN i ∈ (badEigenvalueSet hN : Set ℝ) := by
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [ite_eq_left hm]

lemma badBand_measure_finite_support {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    ∀ᵐ e ∂(surfaceSpectralMeasure hN u).restrict (Ioo 0 (3/16)), e ∈ (badEigenvalueSet hN : Set ℝ) := by
  let P := surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
  have hsub : Ioo (0 : ℝ) (3/16) ⊆ Icc (0 : ℝ) (3/16) := fun _ he => ⟨he.1.le,he.2.le⟩
  have hfix : surfaceSpectralProjection hN (Icc 0 (3/16)) measurableSet_Icc (P u)=P u := by
    have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
      (surfaceSpectralProjection_inter hN (Icc 0 (3/16)) (Ioo 0 (3/16)) measurableSet_Icc measurableSet_Ioo)
    simpa only [inter_eq_right.mpr hsub,mul_apply_eq_comp,P] using hh.symm
  have hS := badPacket_spectral_projection hN (P u)
  rw [hfix] at hS
  have h := surfaceSpectralMeasure_fixed_projection_ae hN (badEigenvalueSet hN : Set ℝ)
    (Finset.measurableSet _) (P u) hS
  simpa only [P,surfaceSpectralMeasure_projection] using h

lemma eventually_badPacket_multiplier_nonnegative {N : ℕ} (hN : 0 < N) :
    ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y, ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re := by
  have hi (i : BadIndex hN) : ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re := by
    by_cases hp : 0 < badEigenvalue hN i
    · let r := Real.sqrt (1/4-badEigenvalue hN i)
      have hmem := badEigenvalue_mem hN i
      have htop := hmem.2
      have hpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hs : r^2=1/4-badEigenvalue hN i := Real.sq_sqrt (by linarith)
      have hhalf : r < 1/2 := by nlinarith [Real.sqrt_nonneg (1/4-badEigenvalue hN i)]
      obtain ⟨c,hc,he⟩ := ClassicalDI.Bessel.eventually_source_transform_lower hpos hhalf
      filter_upwards [he] with Y hYe
      intro hY _
      rw [sameSignPositiveMultiplier,ite_eq_right (by linarith [hmem.2] : ¬1/4 ≤ badEigenvalue hN i)]
      exact (mul_nonneg hc.le (Real.rpow_nonneg (by linarith : 0 ≤ Y) (2*r))).trans (hYe hY)
    · exact Filter.Eventually.of_forall (fun _ _ hh => False.elim (hp hh))
  have hh := (Filter.eventually_all.mpr hi)
  filter_upwards [hh] with Y hY
  intro hY' i hp
  exact hY i hY' hp

lemma eventually_badBand_multiplier_nonnegative {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) :
    ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y,
      ∀ᵐ e ∂(surfaceSpectralMeasure hN u).restrict (Ioo 0 (3/16)),
        0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) e).re := by
  filter_upwards [eventually_badPacket_multiplier_nonnegative hN] with Y hY
  intro hY'
  filter_upwards [badBand_measure_finite_support hN u,ae_restrict_mem measurableSet_Ioo] with e he heB
  obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp he
  rw [← hei]
  exact hY hY' i (by rw [hei]; exact heB.1)

end
end Erdos287.ClassicalDI.Selberg

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform

lemma badBand_multiplier_nonnegative_of_packet {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {Y : ℝ} (hY : 1 ≤ Y)
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re) :
    ∀ᵐ e ∂(surfaceSpectralMeasure hN u).restrict (Ioo 0 (3/16)),
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) e).re := by
  filter_upwards [badBand_measure_finite_support hN u,ae_restrict_mem measurableSet_Ioo] with e he heB
  obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp he
  rw [← hei]
  exact hpacket i (by rw [hei]; exact heB.1)

end
end Erdos287.ClassicalDI.Selberg
