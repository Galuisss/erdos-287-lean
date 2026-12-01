import Erdos287.KuznetsovRadial.SameSignSourceMatrixLimits
import Erdos287.KuznetsovRadial.SameSignMixedSourceGeometry

/-! The actual full mixed-cusp same-sign matrix trace of the native inverse source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- Complete native same-sign source trace, with all geometric and spectral limits paid. -/
theorem native_sameSign_mixed_source_matrix_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => spectrumMatrixSpectralIntegral
      (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
      (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (by exact_mod_cast hm.ne')))
      (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (by exact_mod_cast hn.ne')))
      atTop (𝓝 (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
  classical
  let hu0 : 0 < u := by omega
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnI : ∀ k ∈ ({(n : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    exact hn0
  have hmI : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    exact hm0
  have hnP : (0 : ℝ) < n := by exact_mod_cast hn
  have hmP : (0 : ℝ) < m := by exact_mod_cast hm
  have hboundn : ∀ k ∈ ({(n : ℤ)} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    simp only [Int.natAbs_natCast]
    linarith
  have hboundm : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    simp only [Int.natAbs_natCast]
    linarith
  have ht := sameSignSource_mixedMatrixPairing_tendsto_of_source_trace w hu0 hv g hY
    {(m : ℤ)} {(n : ℤ)} (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn
    (fun R : ℝ => mixedPhysicalGeometricSum hu0 hv hn0 hm0 (Real.exp_pos (-2 * R))
      (sameSignVolterraTransform (cutoffVolterraSource g hY R)))
    (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q)
    (fun R hR => by
      simpa only [mixedDiBandPairing, map_one,
        bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
        bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using
          nativeDI_mixed_sameSign_source_cutoff_trace w hu hv
            (by exact_mod_cast hn : (0 : ℤ) < n) (by exact_mod_cast hm : (0 : ℤ) < m) g hY hR)
    (mixed_source_geometry_tendsto hu0 hv hn hm g hY)
  simpa only [sameSignSourceMixedMatrixPairing, map_one,
    bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
    bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using ht

end

end Erdos287.KuznetsovRadial
