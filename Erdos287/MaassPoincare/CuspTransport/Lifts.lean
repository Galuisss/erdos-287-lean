module

public import Erdos287.MaassPoincare.CuspTransport.Unitary

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

/-- The actual orbit projection is nonsingular for the full hyperbolic measure as well as for the
proved matrix fundamental-domain measure. Countable genuine translates cover the whole surface. -/
lemma surfaceProjection_quasiMeasurePreserving (N : ℕ) :
    QuasiMeasurePreserving (surfaceProjection N) volume (quotientArea N) where
  measurable := measurable_quotient_mk''
  absolutelyContinuous := by
    have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
    have hmap : (volume : Measure UpperHalfPlane).map (surfaceProjection N) =
        Measure.sum (fun _ : effectiveGamma0 N => quotientArea N) := by
      calc
        _ = (Measure.sum (fun g : effectiveGamma0 N => volume.restrict (g • congruenceDomain N))).map
            (surfaceProjection N) := by rw [(isFundamentalDomain_congruenceDomain N).sum_restrict]
        _ = Measure.sum (fun g : effectiveGamma0 N =>
            (volume.restrict (g • congruenceDomain N)).map (surfaceProjection N)) := Measure.map_sum hπ.aemeasurable
        _ = _ := by
          congr 1
          funext g
          exact ((isFundamentalDomain_congruenceDomain N).smul g).projection_respects_measure (quotientArea N) |>.symm
    rw [hmap]
    exact Measure.absolutelyContinuous_sum_left (fun _ => Measure.AbsolutelyContinuous.rfl)

namespace CuspTransport

open CuspNormalizer

noncomputable section

variable {u v : ℕ} (w : Data u v) (hu : 0 < u)

/-- The actual measurable normalized-cusp lift, using the original quotient representative and the
concrete real normalizing matrix. -/
def cuspLift (f : Lp ℂ 2 (quotientArea (u * v))) (z : UpperHalfPlane) : ℂ :=
  surfaceL2Lift f (w.element hu • z)

lemma cuspLift_measurable (f : Lp ℂ 2 (quotientArea (u * v))) : Measurable (cuspLift w hu f) :=
  (surfaceL2Lift_measurable f).comp (w.measurePreserving hu).measurable

lemma cuspLift_invariant (f : Lp ℂ 2 (quotientArea (u * v)))
    (g : effectiveGamma0 (u * v)) (z : UpperHalfPlane) :
    cuspLift w hu f (g • z) = cuspLift w hu f z := by
  change surfaceL2Lift f (w.element hu • (g • z)) = _
  rw [← effectiveConjugate_smul w hu g z]
  exact surfaceL2Lift_invariant f _ _

/-- The genuine normalized-cusp lift and the actual unitary quotient lift agree almost everywhere
for the full hyperbolic area, independently of all representative choices. -/
lemma surfaceL2Lift_unitary_ae (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceL2Lift (unitary w hu f) =ᵐ[volume] cuspLift w hu f := by
  have hrep := (surfaceL2MeasurableRep_ae (unitary w hu f)).symm.trans
    ((unitary_coe_ae w hu f).trans ((surfaceEquiv_measurePreserving w hu).quasiMeasurePreserving.ae
      (surfaceL2MeasurableRep_ae f)))
  have hh := (surfaceProjection_quasiMeasurePreserving (u * v)).ae hrep
  filter_upwards [hh] with z hz
  change surfaceL2MeasurableRep (unitary w hu f) (surfaceProjection (u * v) z) =
    surfaceL2MeasurableRep f (surfaceProjection (u * v) (w.element hu • z))
  rw [← surfaceEquiv_projection w hu z]
  exact hz

lemma cuspLift_memLp_highStrip (hv : 0 < v) (f : Lp ℂ 2 (quotientArea (u * v)))
    {b : ℝ} (hb : 0 < b) : MemLp (cuspLift w hu f) 2 (volume.restrict (highStrip b)) :=
  (surfaceL2Lift_memLp_highStrip (Nat.mul_pos hu hv) (unitary w hu f) hb).ae_eq
    (ae_restrict_of_ae (surfaceL2Lift_unitary_ae w hu f))

lemma cuspLift_highStrip_square_mass_le (hv : 0 < v) (f : Lp ℂ 2 (quotientArea (u * v)))
    {b : ℝ} (hb : 0 < b) :
    (∫ z in highStrip b, ‖cuspLift w hu f z‖ ^ 2) ≤
      (1 + Real.pi / (((u * v : ℕ) : ℝ) * b)) * ‖f‖ ^ 2 := by
  have heq : (∫ z in highStrip b, ‖cuspLift w hu f z‖ ^ 2) =
      ∫ z in highStrip b, ‖surfaceL2Lift (unitary w hu f) z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (surfaceL2Lift_unitary_ae w hu f)] with z hz
    rw [hz]
  rw [heq]
  simpa only [unitary_norm] using surfaceL2Lift_highStrip_square_mass_le (Nat.mul_pos hu hv) (unitary w hu f) hb

end

end CuspTransport

end Erdos287.MaassPoincare
