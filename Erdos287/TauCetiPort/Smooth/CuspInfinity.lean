module

public import Erdos287.SpectralGap.Hecke.CuspPeriodic
public import Erdos287.SpectralProbe.Pairing
public import Erdos287.MaassPoincare.CuspInfinitySpace

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap
open scoped MatrixGroups ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual normalized all-cusp condition implies the original width-one infinity constant
term vanishes at every positive height. -/
theorem allCuspidal_heightFourierCoefficient_zero {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) (hc : IsAllCuspidal hN F) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F.val 0 y = 0 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hyN : 0 < y / N := div_pos hy hNR
  let f : ℝ → ℂ := fun x => F.val (horocyclePoint x y hy)
  have hf : Continuous f := F.property.2.1.continuous.comp (horocyclePoint_continuous hy)
  have hp : Function.Periodic f 1 := by
    intro x
    have hh := smooth_horizontal_periodic F 1 (horocyclePoint x y hy)
    rw [← horocyclePoint_add_int] at hh
    simpa only [Int.cast_one] using hh
  have hcoord (x : ℝ) :
      modularCuspChart hN F (1 : SL(2, ℤ)) (UpperHalfPlane.ofComplex ⟨x, y / N⟩) = f (N * x) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y / N⟩ : ℂ)) hyN]
    change F.val ((1 : SL(2, ℤ)) • (widthDilation hN • horocyclePoint x (y / N) hyN)) = _
    rw [one_smul]
    change F.val (widthDilation hN • horocyclePoint x (y / N) hyN) =
      F.val (horocyclePoint ((N : ℝ) * x) y hy)
    apply congrArg F.val
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (widthDilation hN • horocyclePoint x (y / N) hyN).re = (N : ℝ) * x
      rw [widthDilation_re, horocyclePoint_re]
    · change (widthDilation hN • horocyclePoint x (y / N) hyN).im = y
      rw [widthDilation_im, horocyclePoint_im]
      field_simp [hNR.ne']
  have hz := hc (1 : SL(2, ℤ)) (y / N) hyN
  simp only [heightFourierCoefficient, phase, neg_zero, Int.cast_zero, zero_mul,
    Complex.exp_zero, mul_one, hcoord] at hz
  have hNint : (∫ x in (0 : ℝ)..(N : ℝ), f x) = 0 := by
    have hh := intervalIntegral.smul_integral_comp_mul_left f (a := (0 : ℝ)) (b := 1) (N : ℝ)
    simp only [mul_zero, mul_one] at hh
    rw [hz, smul_zero] at hh
    exact hh.symm
  have hmean := Hecke.periodic_integral_eq_zero_of_nat_multiple hf hp hN hNint
  rw [heightFourierCoefficient_eq F.val 0 hy]
  simpa only [fourierCoefficient, phase, neg_zero, Int.cast_zero, zero_mul,
    Complex.exp_zero, mul_one, f] using hmean

/-- The original quotient Hilbert vector of every genuine all-cuspidal smooth function belongs
to the original infinity constant-term kernel. -/
theorem allCuspidal_embedding_mem_cuspInfinitySpace {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) (hc : IsAllCuspidal hN F) :
    smoothL2Embedding N F ∈ cuspInfinitySpace hN := by
  apply (mem_cuspInfinitySpace_iff_inner hN _).mpr
  intro φ hφ b B hb hcut
  change inner ℂ (SpectralProbe.continuousSurfaceVector F.property.2.1.continuous F.property.1 F.property.2.2)
    (poincareL2 hN 0 hφ.continuous hb hcut) = 0
  rw [SpectralProbe.continuousSurfaceVector_inner_poincare hN F.property.2.1.continuous
    F.property.1 F.property.2.2 0 hφ.continuous hb hcut]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [allCuspidal_heightFourierCoefficient_zero hN F hc hy, map_zero, mul_zero, smul_zero, Pi.zero_apply]

end

end Erdos287.TauCetiPort.Smooth
