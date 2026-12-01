module

public import Erdos287.SpectralGap.NormalizedCuspEnergy
public import Erdos287.MaassPoincare.CuspTransport.Lifts
public import Erdos287.PoincareBound.Hilbert

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma surfaceL2Lift_add_ae {N : ℕ} (u v : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (u + v) =ᵐ[volume] surfaceL2Lift u + surfaceL2Lift v := by
  have hq : surfaceL2MeasurableRep (u + v) =ᵐ[quotientArea N]
      surfaceL2MeasurableRep u + surfaceL2MeasurableRep v := by
    filter_upwards [surfaceL2MeasurableRep_ae (u + v), surfaceL2MeasurableRep_ae u,
      surfaceL2MeasurableRep_ae v, Lp.coeFn_add u v] with q hsum hu hv hadd
    change (u + v) q = surfaceL2MeasurableRep (u + v) q at hsum
    rw [← hsum, hadd, Pi.add_apply, hu, hv]
    rfl
  filter_upwards [(surfaceProjection_quasiMeasurePreserving N).ae hq] with z hz
  exact hz

lemma surfaceL2Lift_smul_ae {N : ℕ} (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (c • u) =ᵐ[volume] c • surfaceL2Lift u := by
  have hq : surfaceL2MeasurableRep (c • u) =ᵐ[quotientArea N] c • surfaceL2MeasurableRep u := by
    filter_upwards [surfaceL2MeasurableRep_ae (c • u), surfaceL2MeasurableRep_ae u,
      Lp.coeFn_smul c u] with q hcu hu hsmul
    change (c • u) q = surfaceL2MeasurableRep (c • u) q at hcu
    rw [← hcu, hsmul, Pi.smul_apply, hu]
    rfl
  filter_upwards [(surfaceProjection_quasiMeasurePreserving N).ae hq] with z hz
  exact hz

/-- The actual measurable width-one lift of an arbitrary original quotient `L²` vector at every
integral modular cusp. -/
def normalizedL2CuspLift {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (z : UpperHalfPlane) : ℂ :=
  surfaceL2Lift u (g • (widthDilation hN • z))

lemma normalizedCuspAction_measurePreserving {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) :
    MeasurePreserving (fun z : UpperHalfPlane => g • (widthDilation hN • z)) volume volume :=
  (modular_measurePreserving g).comp (widthDilation_measurePreserving hN)

lemma normalizedL2CuspLift_measurable {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) : Measurable (normalizedL2CuspLift hN g u) :=
  (surfaceL2Lift_measurable u).comp (normalizedCuspAction_measurePreserving hN g).measurable

theorem normalizedL2CuspLift_integrable_and_mass_le {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖normalizedL2CuspLift hN g u z‖ ^ 2) (highStrip b) ∧
      (∫ z in highStrip b, ‖normalizedL2CuspLift hN g u z‖ ^ 2) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ‖u‖ ^ 2 := by
  have hI : IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) (congruenceDomain N) :=
    (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_memLp_fundamentalDomain u).aestronglyMeasurable).mp
      (surfaceL2Lift_memLp_fundamentalDomain u)
  have hh := normalized_chart_integrable_and_integral_le hN (fun z => ‖surfaceL2Lift u z‖ ^ 2)
    ((surfaceL2Lift_measurable u).norm.pow_const 2) (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (surfaceL2Lift_invariant u h z)) hI (effectiveProjection g) hb
  simpa only [effectiveProjection_smul, normalizedL2CuspLift, surfaceL2Lift_square_mass] using hh

lemma normalizedL2CuspLift_memLp {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    MemLp (normalizedL2CuspLift hN g u) 2 (volume.restrict (highStrip b)) :=
  (memLp_two_iff_integrable_sq_norm (normalizedL2CuspLift_measurable hN g u).aestronglyMeasurable).mpr
    (normalizedL2CuspLift_integrable_and_mass_le hN g u hb).1

def cuspLpValue {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (u : Lp ℂ 2 (quotientArea N)) : Lp ℂ 2 (volume.restrict (highStrip b)) :=
  (normalizedL2CuspLift_memLp hN g u hb).toLp (normalizedL2CuspLift hN g u)

lemma cuspLpValue_add {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (u v : Lp ℂ 2 (quotientArea N)) : cuspLpValue hN g hb (u + v) = cuspLpValue hN g hb u + cuspLpValue hN g hb v := by
  apply Lp.ext
  have hae := ae_restrict_of_ae (s := highStrip b) ((normalizedCuspAction_measurePreserving hN g).quasiMeasurePreserving.ae
    (surfaceL2Lift_add_ae u v))
  filter_upwards [(normalizedL2CuspLift_memLp hN g (u + v) hb).coeFn_toLp,
    (normalizedL2CuspLift_memLp hN g u hb).coeFn_toLp,
    (normalizedL2CuspLift_memLp hN g v hb).coeFn_toLp,
    Lp.coeFn_add (cuspLpValue hN g hb u) (cuspLpValue hN g hb v), hae] with z hs hu hv hadd he
  change cuspLpValue hN g hb (u + v) z = _ at hs
  change cuspLpValue hN g hb u z = _ at hu
  change cuspLpValue hN g hb v z = _ at hv
  rw [hs, hadd, Pi.add_apply, hu, hv]
  exact he

lemma cuspLpValue_smul {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) : cuspLpValue hN g hb (c • u) = c • cuspLpValue hN g hb u := by
  apply Lp.ext
  have hae := ae_restrict_of_ae (s := highStrip b) ((normalizedCuspAction_measurePreserving hN g).quasiMeasurePreserving.ae
    (surfaceL2Lift_smul_ae c u))
  filter_upwards [(normalizedL2CuspLift_memLp hN g (c • u) hb).coeFn_toLp,
    (normalizedL2CuspLift_memLp hN g u hb).coeFn_toLp,
    Lp.coeFn_smul c (cuspLpValue hN g hb u), hae] with z hs hu hsmul he
  change cuspLpValue hN g hb (c • u) z = _ at hs
  change cuspLpValue hN g hb u z = _ at hu
  rw [hs, hsmul, Pi.smul_apply, hu]
  exact he

lemma cuspLpValue_norm_sq_le {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖cuspLpValue hN g hb u‖ ^ 2 ≤ ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ‖u‖ ^ 2 := by
  have he : ‖cuspLpValue hN g hb u‖ ^ 2 = ∫ z in highStrip b, ‖normalizedL2CuspLift hN g u z‖ ^ 2 := by
    rw [PoincareBound.l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [(normalizedL2CuspLift_memLp hN g u hb).coeFn_toLp] with z hz
    change cuspLpValue hN g hb u z = _ at hz
    rw [hz]
  rw [he]
  exact (normalizedL2CuspLift_integrable_and_mass_le hN g u hb).2

/-- A genuine bounded linear cusp pullback from the original quotient Hilbert space, at every
integral modular cusp, with its explicit norm bound proved from actual packing. -/
def cuspLpPullback {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (volume.restrict (highStrip b)) := by
  let C := (N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact LinearMap.mkContinuous
    { toFun := cuspLpValue hN g hb
      map_add' := cuspLpValue_add hN g hb
      map_smul' := cuspLpValue_smul hN g hb }
    (Real.sqrt C) (fun u => by
      change ‖cuspLpValue hN g hb u‖ ≤ Real.sqrt C * ‖u‖
      have hs := cuspLpValue_norm_sq_le hN g hb u
      change ‖cuspLpValue hN g hb u‖ ^ 2 ≤ C * ‖u‖ ^ 2 at hs
      have hsq := Real.sq_sqrt hC
      have hprod : (Real.sqrt C * ‖u‖) ^ 2 = C * ‖u‖ ^ 2 := by rw [mul_pow, hsq]
      nlinarith [norm_nonneg (cuspLpValue hN g hb u), mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u)])

end

end Erdos287.SpectralGap
