import Erdos287.KuznetsovRadial.SameSignOrdinaryCutoffTrace
import Erdos287.KuznetsovRadial.SameSignSourceOrdinaryLimits
import Erdos287.KuznetsovRadial.SameSignOrdinarySourceGeometry
import Erdos287.KuznetsovRadial.SameSignVolterraDiagonal

/-! The complete ordinary native inverse-source trace, retaining its actual diagonal. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ContDiff

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem nativeDI_ordinary_sameSign_source_cutoff_trace {N : ℕ} (hN : 0 < N)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m) {Y R : ℝ}
    (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) :
    Tendsto (fun j : ℕ => inner ℂ (bandRadialCoefficient hN (j : ℝ) m (ne_of_gt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) (cutoffVolterraSource g hY R))
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 ((if n = m then ordinarySameSignCutoffDiagonal (cutoffVolterraSource g hY R) else 0) +
        ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_gt hm) (Real.exp_pos (-2 * R))
          (sameSignVolterraTransform (cutoffVolterraSource g hY R)))) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hlU : Real.exp (-2 * R) ≤ Real.exp (2 * R) := Real.exp_le_exp.mpr (by linarith)
  have hφ := cutoffVolterraSource_contDiff g hY hR0
  have hcut : ∀ P, cutoffVolterraSource g hY R P ≠ 0 →
      Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  apply sameSignSource_ordinary_singleton_di_tendsto_of_cutoff_trace hN n m
    (ne_of_gt hn) (ne_of_gt hm) g hY hR
    (fun D => (if n = m then ordinarySameSignCutoffDiagonal (cutoffVolterraSource g hY R) else 0) +
      ordinarySameSignCutoffGeometricSum N (ne_of_gt hn) (ne_of_gt hm)
        (Real.exp_pos (-2 * R)) (cutoffVolterraSource g hY R) D)
  · intro D hD
    exact nativeDI_ordinary_sameSign_cutoff_trace hN hn hm hφ
      (Real.exp_pos (-2 * R)) hlU (zero_lt_one.trans_le hD) hcut
  · exact tendsto_const_nhds.add (ordinarySameSignCutoffGeometricSum_tendsto N
      (ne_of_gt hn) (ne_of_gt hm) hφ (Real.exp_pos (-2 * R)) hcut)

theorem ordinarySameSignCutoffDiagonal_source_tendsto {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun R : ℝ => ordinarySameSignCutoffDiagonal (cutoffVolterraSource g hY R)) atTop
      (𝓝 (hankelSourceTransform g 1 / (2 * Real.pi : ℂ))) := by
  have ht := (integral_cutoffVolterraSource_tendsto g hY).const_smul (1 / (2 * Real.pi) : ℝ)
  have he (z : ℂ) : (1 / (2 * Real.pi) : ℝ) • z = z / (2 * Real.pi : ℂ) := by
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  simpa only [ordinarySameSignCutoffDiagonal, he] using ht

/-- The full actual positive-spectrum source trace, including the genuine inverse-source mass. -/
theorem native_sameSign_ordinary_source_matrix_trace {N : ℕ} (hN : 0 < N)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ))
      (bandLaplacian_isSelfAdjoint hN (j : ℝ))
      (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
      (bandRadialCoefficient hN (j : ℝ) m (by exact_mod_cast hm.ne'))
      (bandRadialCoefficient hN (j : ℝ) n (by exact_mod_cast hn.ne'))) atTop
      (𝓝 ((if n = m then hankelSourceTransform g 1 / (2 * Real.pi : ℂ) else 0) +
        ∑' q : Modulus N, ordinaryLinearGeometricTerm n m
          (fun x => g.physical x - neumannProjection g x) q)) := by
  classical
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
  have ht := sameSignSource_ordinaryMatrixPairing_tendsto_of_source_trace hN g hY
    {(m : ℤ)} {(n : ℤ)} (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn
    (fun R : ℝ => (if n = m then ordinarySameSignCutoffDiagonal (cutoffVolterraSource g hY R) else 0) +
      ordinaryPhysicalGeometricSum N hn0 hm0 (Real.exp_pos (-2 * R))
        (sameSignVolterraTransform (cutoffVolterraSource g hY R)))
    ((if n = m then hankelSourceTransform g 1 / (2 * Real.pi : ℂ) else 0) +
      ∑' q : Modulus N, ordinaryLinearGeometricTerm n m (fun x => g.physical x - neumannProjection g x) q)
    (fun R hR => by
      simpa only [diBandPairing, map_one, Int.natCast_inj,
        bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
        bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using
          nativeDI_ordinary_sameSign_source_cutoff_trace hN
            (by exact_mod_cast hn : (0 : ℤ) < n) (by exact_mod_cast hm : (0 : ℤ) < m) g hY hR)
    (by
      apply Tendsto.add _ (ordinary_source_geometry_tendsto hn hm g hY)
      by_cases hnm : n = m
      · simpa only [hnm, ↓reduceIte] using ordinarySameSignCutoffDiagonal_source_tendsto g hY
      · simp only [hnm, ↓reduceIte]
        exact tendsto_const_nhds)
  simpa only [sameSignSourceOrdinaryMatrixPairing, map_one,
    bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
    bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using ht

end

end Erdos287.KuznetsovRadial
