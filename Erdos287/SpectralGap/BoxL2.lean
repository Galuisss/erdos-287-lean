module

public import Erdos287.SpectralGap.BoxCoordinates
public import Erdos287.PoincareBound.Hilbert
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

def cuspBoxMeasure (b B : ℝ) : Measure UpperHalfPlane := volume.restrict (cuspBox b B)

lemma cuspBoxMeasure_isFinite {b B : ℝ} (hb : 0 < b) : IsFiniteMeasure (cuspBoxMeasure b B) where
  measure_univ_lt_top := by
    rw [cuspBoxMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (cuspBox_subset_heightBox b B)).trans_lt (isCompact_heightBox hb B).measure_lt_top

lemma continuous_memLp_cuspBox {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    {b B : ℝ} (hb : 0 < b) : MemLp F 2 (cuspBoxMeasure b B) := by
  apply (memLp_two_iff_integrable_sq_norm hF.measurable.aestronglyMeasurable).mpr
  exact ((hF.norm.pow 2).continuousOn.integrableOn_compact (isCompact_heightBox hb B)).mono_set
    (cuspBox_subset_heightBox b B)

def boxValue {N : ℕ} (F : smoothL2Domain N) {b B : ℝ} (hb : 0 < b) :
    Lp ℂ 2 (cuspBoxMeasure b B) :=
  (continuous_memLp_cuspBox F.property.2.1.continuous hb).toLp F.val

def boundedToBoxLp {b B : ℝ} (hb : 0 < b) :
    BoundedContinuousFunction UpperHalfPlane ℂ →L[ℂ] Lp ℂ 2 (cuspBoxMeasure b B) := by
  letI := cuspBoxMeasure_isFinite (B := B) hb
  exact BoundedContinuousFunction.toLp 2 (cuspBoxMeasure b B) ℂ

lemma boundedToBoxLp_coe {b B : ℝ} (hb : 0 < b) (g : BoundedContinuousFunction UpperHalfPlane ℂ) :
    boundedToBoxLp (B := B) hb g =ᵐ[cuspBoxMeasure b B] g := by
  letI := cuspBoxMeasure_isFinite (B := B) hb
  exact BoundedContinuousFunction.coeFn_toLp 2 (cuspBoxMeasure b B) ℂ g

lemma boxValue_sub_bounded_norm_sq {N : ℕ} (F : smoothL2Domain N) {b B : ℝ} (hb : 0 < b)
    (g : BoundedContinuousFunction UpperHalfPlane ℂ) :
    ‖boxValue (B := B) F hb - boundedToBoxLp hb g‖ ^ 2 =
      ∫ z in cuspBox b B, ‖F.val z - g z‖ ^ 2 := by
  rw [PoincareBound.l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (boxValue (B := B) F hb) (boundedToBoxLp (B := B) hb g),
    (continuous_memLp_cuspBox (B := B) F.property.2.1.continuous hb).coeFn_toLp,
    boundedToBoxLp_coe (B := B) hb g] with z hsub hF hg
  change boxValue (B := B) F hb z = F.val z at hF
  rw [hsub, Pi.sub_apply, hF, hg]

end

end Erdos287.SpectralGap
