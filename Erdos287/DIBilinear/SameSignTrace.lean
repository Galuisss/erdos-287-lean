import Erdos287.DIBilinear.NatColumns
import Erdos287.KuznetsovRadial.SameSignMixedTrace

/-! The actual mixed same-sign finite-column trace under the original radial spectral gap. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
  DoubleHeight HolomorphicPoincare
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def sameSignMixedGeometry {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) *
    mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) hu hv (by exact_mod_cast (hn n n.property).ne')
      (by exact_mod_cast (hm m m.property).ne') (div_pos (Real.exp_pos (-10)) hY) g.physical

def mixedHolomorphicPairing {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 0 < u) {Y : ℝ} (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m

lemma mixedMaass_eq_complete {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (U : ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hgapm : surfaceSpectralProjection (Nat.mul_pos hu hv) (Ioo 0 SingleExchange.lowerExceptionalEdge) measurableSet_Ioo
      (bandRadialCoefficient (Nat.mul_pos hu hv) U (m : ℤ) (by exact_mod_cast hm.ne')) = 0)
    (hgapn : surfaceSpectralProjection (Nat.mul_pos hu hv) (Ioo 0 SingleExchange.lowerExceptionalEdge) measurableSet_Ioo
      (bandRadialCoefficient (Nat.mul_pos hu hv) U (n : ℤ) (by exact_mod_cast hn.ne')) = 0) :
    sameSignMixedMaassBandPairing w hu hv U g n m hn hm =
      inner ℂ (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) U (m : ℤ) (by exact_mod_cast hm.ne')))
        (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U)
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
          (completeSameSignProfile (Nat.mul_pos hu hv) U g hY)
          (bandRadialCoefficient (Nat.mul_pos hu hv) U (n : ℤ) (by exact_mod_cast hn.ne'))) := by
  let hN := Nat.mul_pos hu hv
  rw [sameSignMixedMaassBandPairing, complexContinuousCalculus_pairing_spectrum]
  apply spectrumMatrixSpectralIntegral_congr_ae_pair
  · have he := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U) _
      (bandRadialCoefficient_projection hN U (m : ℤ) (by exact_mod_cast hm.ne'))
    change scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) (by exact_mod_cast hm.ne'))) =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (bandRadialCoefficient hN U (m : ℤ) (by exact_mod_cast hm.ne')) at he
    rw [he]
    filter_upwards [bandRadialCoefficient_scalar_support_of_gap hN U (m : ℤ) (by exact_mod_cast hm.ne') hgapm] with r hr
    exact (completeSameSignProfile_eq_native hN U g hY r hr).symm
  · filter_upwards [bandRadialCoefficient_scalar_support_of_gap hN U (n : ℤ) (by exact_mod_cast hn.ne') hgapn] with r hr
    exact (completeSameSignProfile_eq_native hN U g hY r hr).symm

theorem native_sameSign_mixed_columns_trace {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hgapI : ∀ U : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) U
      (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ U : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) U
      (natCarrier J) (natCarrier_nonzero J hn)) :
    Tendsto (fun j : ℕ => mixedHolomorphicPairing w (by omega : 0 < u) g I J a b -
      inner ℂ (CuspTransport.unitary w (by omega : 0 < u)
        (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) I a))
        (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (completeSameSignProfile (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) g hY)
          (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) J b))) atTop
      (𝓝 (sameSignMixedGeometry (by omega : 0 < u) hv I J a b hm hn g (zero_lt_one.trans_le hY))) := by
  let hu0 : 0 < u := by omega
  let hN := Nat.mul_pos hu0 hv
  let f (j : ℕ) (m : I) (n : J) : ℂ := (star (a m) * b n) *
    (mixedNeumannHolomorphicSpectrum w hu0 g n m -
      sameSignMixedMaassBandPairing w hu0 hv (j : ℝ) g n m (hn n n.property) (hm m m.property))
  have ht : Tendsto (fun j => ∑ m : I, ∑ n : J, f j m n) atTop
      (𝓝 (sameSignMixedGeometry hu0 hv I J a b hm hn g (zero_lt_one.trans_le hY))) := by
    apply tendsto_finsetSum
    intro m hmI
    apply tendsto_finsetSum
    intro n hnJ
    exact (native_sameSign_mixed_trace w hu hv (hn n n.property) (hm m m.property) g hY).const_mul _
  have he (j : ℕ) : mixedHolomorphicPairing w hu0 g I J a b -
      inner ℂ (CuspTransport.unitary w hu0 (natBandColumn hN (j : ℝ) I a))
        (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
          (completeSameSignProfile hN (j : ℝ) g hY) (natBandColumn hN (j : ℝ) J b)) =
      ∑ m : I, ∑ n : J, f j m n := by
    rw [natBandColumn_eq_radial_sum hN _ I a hm, natBandColumn_eq_radial_sum hN _ J b hn]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold mixedHolomorphicPairing
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hmI
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hnJ
    have hgm := hgapI (j : ℝ) (m : ℤ) (Finset.mem_image.mpr ⟨m, m.property, rfl⟩)
    have hgn := hgapJ (j : ℝ) (n : ℤ) (Finset.mem_image.mpr ⟨n, n.property, rfl⟩)
    dsimp only [f]
    rw [mixedMaass_eq_complete w hu0 hv (j : ℝ) (hn n n.property) (hm m m.property) g hY hgm hgn]
    simp only [starRingEnd_apply]
    ring
  simpa only [← he] using ht

end
end Erdos287.DIBilinear
