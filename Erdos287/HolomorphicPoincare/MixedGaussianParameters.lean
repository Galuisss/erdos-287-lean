import Erdos287.HolomorphicPoincare.MixedGaussianGeometry
import Erdos287.HolomorphicPoincare.MixedGaussianModuli

/-! Exact mixed Gaussian terms in complete modulus, unit and translate coordinates. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm

set_option backward.isDefEq.respectTransparency false

theorem realGaussianTerm_eq_of_mixedRows {u v : ℕ} (w r s : Data u v) (hu : 0 < u) (hv : 0 < v)
    (he : positiveRepresentative (r.c, r.d) = positiveRepresentative (s.c, s.d)) (n : ℕ) (ε : ℝ) :
    realGaussianTerm n ε (r.element hu) = realGaussianTerm n ε (s.element hu) := by
  have hcoset : mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩ =
      mkCoset ⟨Data.relativeElement w s, Data.relativeElement_mem_Gamma0 w s⟩ :=
    Quotient.sound ((relativeElement_cosetRow_iff w r s hu hv).mpr he)
  have hh := congrArg (fun q : CuspCoset (u * v) => gaussianTerm n ε q ∣[(2 : ℤ)] normalizerGL w hu) hcoset
  simpa only [gaussianTerm_slash_relativeElement] using hh

theorem gaussianTerm_slash_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n : ℕ) (ε : ℝ) (p : MixedRowParameters u v) :
    gaussianTerm n ε (mixedParametersCosetEquiv w hu hv p) ∣[(2 : ℤ)] normalizerGL w (by omega) =
      realGaussianTerm n ε ((mixedParameterData p).element (by omega)) := by
  change gaussianTerm n ε (MixedPositiveRow.coset w (mixedParameterRow p)) ∣[(2 : ℤ)] normalizerGL w (by omega) = _
  rw [MixedPositiveRow.coset, gaussianTerm_slash_relativeElement]
  apply realGaussianTerm_eq_of_mixedRows w _ _ (by omega) hv
  exact congrArg positiveRepresentative (MixedPositiveRow.datum_row (mixedParameterRow p))

theorem mixedRowOfUnit_reciprocalPhase {u v : ℕ} (n : ℕ) (q : MixedModulus u v)
    (d : (ZMod (v * q.val))ˣ) :
    phase n (((mixedRowOfUnit u v q.val q.property.2 d).datum.a : ℝ) / (v * q.val : ℕ)) =
      Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (d : ZMod (v * q.val)) := by
  have hh := mixedRowOfUnit_phase u v q.val q.property.2 (n : ℤ) 0 d
  simp only [phase_zero, mul_one, Int.cast_zero, zero_mul, zero_add] at hh
  rw [hh]
  simp only [Kloosterman.reciprocalPhase, d.isUnit, ite_eq_left, ZMod.inv_coe_unit,
    mixedReciprocalFrequency, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem mixedGaussian_parameterRow {u v : ℕ} (hu : 0 < u) (n : ℕ) (ε : ℝ)
    (q : MixedModulus u v) (d : (ZMod (v * q.val))ˣ) (k : ℤ) (z : UpperHalfPlane) :
    realGaussianTerm n ε ((mixedParameterData ⟨q, d, k⟩).element hu) z =
      Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (d : ZMod (v * q.val)) *
        ((1 / (mixedRealModulus q : ℂ) ^ 2) * gaussianLineKernel n (mixedRealModulus q) ε z.im
          ((z.re + k) + ((d : ZMod (v * q.val)).val : ℝ) / (v * q.val : ℕ))) := by
  have hq : (v : ℝ) * q.val ≠ 0 := by rw [← Nat.cast_mul]; exact_mod_cast q.property.1.ne'
  have hc : (mixedRowOfUnit u v q.val q.property.2 d).datum.c = (q.val : ℤ) := rfl
  have hdc : (mixedRowOfUnit u v q.val q.property.2 d).datum.d = (((d : ZMod (v * q.val)).val : ℕ) : ℤ) := rfl
  have hqr : (v : ℝ) * (mixedRowOfUnit u v q.val q.property.2 d).datum.c ≠ 0 := by
    simpa only [hc, Int.cast_natCast] using hq
  have hz : horocyclePoint z.re z.im z.im_pos = z := by ext <;> rfl
  rw [show (mixedParameterData ⟨q, d, k⟩).element hu =
      (mixedRowOfUnit u v q.val q.property.2 d).datum.element hu * realTranslation (k : ℝ) by
    exact mixed_rightShift_element _ hu k,
    realGaussianTerm_rightTranslation, ← hz, ← horocyclePoint_add_int,
    mixedGaussianTerm_eq_line _ hu hqr]
  simp only [hc, hdc, Int.cast_natCast, ← Nat.cast_mul, mixedRowOfUnit_reciprocalPhase, mixedRealModulus,
    horocyclePoint_im, horocyclePoint_re]

end
end Erdos287.HolomorphicPoincare
