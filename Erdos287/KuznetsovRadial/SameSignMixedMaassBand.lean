import Erdos287.KuznetsovRadial.SameSignSourceRadialCutoff
import Erdos287.KuznetsovRadial.SameSignPositiveMultiplier

/-! The native full-positive mixed-cusp Maass multiplier on the actual coefficient vectors. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def sameSignMixedMaassBandPairing {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (U : ℝ) {Y : ℝ} (g : LogTest Y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) U)
    (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
    (fun t => sameSignPositiveMultiplier g (t : ℝ))
    (CuspTransport.unitary w hu
      (bandRadialCoefficient (Nat.mul_pos hu hv) U m (by exact_mod_cast hm.ne')))
    (bandRadialCoefficient (Nat.mul_pos hu hv) U n (by exact_mod_cast hn.ne'))

lemma sameSignMixedSourceMatrix_eq_neg {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) U)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
      (fun t => 2 * sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2 * spectralOrder (t : ℝ)))
      (CuspTransport.unitary w hu
        (bandRadialCoefficient (Nat.mul_pos hu hv) U m (by exact_mod_cast hm.ne')))
      (bandRadialCoefficient (Nat.mul_pos hu hv) U n (by exact_mod_cast hn.ne')) =
      -sameSignMixedMaassBandPairing w hu hv U g n m hn hm := by
  let hN := Nat.mul_pos hu hv
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ := bandRadialCoefficient_scalar_positive hN U (m : ℤ) hm0
  have h₂ := bandRadialCoefficient_scalar_positive hN U (n : ℤ) hn0
  have hmeasure := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U)
    _ (bandRadialCoefficient_projection hN U (m : ℤ) hm0)
  change scalarMeasure (bandLaplacian hN U) _
      (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) hm0)) =
    scalarMeasure (bandLaplacian hN U) _ (bandRadialCoefficient hN U (m : ℤ) hm0) at hmeasure
  have hpos : ∀ᵐ t : spectrum ℝ (bandLaplacian hN U)
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) hm0)), 0 < (t : ℝ) := by
    rw [hmeasure]
    exact h₁
  have he := sameSignSource_matrix_eq_negativeDI (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) g hY
    (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) hm0))
    (bandRadialCoefficient hN U (n : ℤ) hn0) hpos h₂
  exact he.trans (spectrumMatrixSpectralIntegral_neg (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) (fun t => sameSignPositiveMultiplier g (t : ℝ)) _ _)

end

end Erdos287.KuznetsovRadial
