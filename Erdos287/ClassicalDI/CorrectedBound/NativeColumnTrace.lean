import Erdos287.ClassicalDI.CorrectedBound.Profile
import Erdos287.DIBilinear.SameSignTrace

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear DoubleHeight HolomorphicPoincare
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem mixedMaass_eq_profile_of_support {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hsupportm : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (bandRadialCoefficient (Nat.mul_pos hu hv) T (m : ℤ) (by exact_mod_cast hm.ne')),
        r.val ∈ Icc (3 / 16) T)
    (hsupportn : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (bandRadialCoefficient (Nat.mul_pos hu hv) T (n : ℤ) (by exact_mod_cast hn.ne')),
        r.val ∈ Icc (3 / 16) T) :
    sameSignMixedMaassBandPairing w hu hv T g n m hn hm =
      inner ℂ
        (CuspTransport.unitary w hu
          (bandRadialCoefficient (Nat.mul_pos hu hv) T (m : ℤ) (by exact_mod_cast hm.ne')))
        (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
          (CorrectedBound.completeSameSignProfile (Nat.mul_pos hu hv) T g hY)
          (bandRadialCoefficient (Nat.mul_pos hu hv) T (n : ℤ) (by exact_mod_cast hn.ne'))) := by
  let hN := Nat.mul_pos hu hv
  rw [sameSignMixedMaassBandPairing, complexContinuousCalculus_pairing_spectrum]
  apply spectrumMatrixSpectralIntegral_congr_ae_pair
  · have he := band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint hN T)
      _ (bandRadialCoefficient_projection hN T (m : ℤ) (by exact_mod_cast hm.ne'))
    change scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (CuspTransport.unitary w hu
          (bandRadialCoefficient hN T (m : ℤ) (by exact_mod_cast hm.ne'))) =
      scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T (m : ℤ) (by exact_mod_cast hm.ne')) at he
    rw [he]
    filter_upwards [hsupportm] with r hr
    exact (CorrectedBound.completeSameSignProfile_eq_native hN T g hY r hr).symm
  · filter_upwards [hsupportn] with r hr
    exact (CorrectedBound.completeSameSignProfile_eq_native hN T g hY r hr).symm

theorem native_sameSign_mixed_columns_trace_of_support {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hsupportI : ∀ (T : ℝ) (m : ℕ) (hmI : m ∈ I),
      ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) T)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) T (m : ℤ)
          (by exact_mod_cast (hm m hmI).ne')), r.val ∈ Icc (3 / 16) T)
    (hsupportJ : ∀ (T : ℝ) (n : ℕ) (hnJ : n ∈ J),
      ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) T)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) T (n : ℤ)
          (by exact_mod_cast (hn n hnJ).ne')), r.val ∈ Icc (3 / 16) T) :
    Tendsto (fun j : ℕ => mixedHolomorphicPairing w (by omega : 0 < u) g I J a b -
      inner ℂ
        (CuspTransport.unitary w (by omega : 0 < u)
          (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) I a))
        (complexContinuousCalculus
          (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (CorrectedBound.completeSameSignProfile
            (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) g hY)
          (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) J b))) atTop
      (𝓝 (sameSignMixedGeometry (by omega : 0 < u) hv I J a b hm hn g
        (zero_lt_one.trans_le hY))) := by
  let hu0 : 0 < u := by omega
  let hN := Nat.mul_pos hu0 hv
  let f (j : ℕ) (m : I) (n : J) : ℂ := (star (a m) * b n) *
    (mixedNeumannHolomorphicSpectrum w hu0 g n m -
      sameSignMixedMaassBandPairing w hu0 hv (j : ℝ) g n m (hn n n.property) (hm m m.property))
  have ht : Tendsto (fun j => ∑ m : I, ∑ n : J, f j m n) atTop
      (𝓝 (sameSignMixedGeometry hu0 hv I J a b hm hn g (zero_lt_one.trans_le hY))) := by
    apply tendsto_finsetSum
    intro m _
    apply tendsto_finsetSum
    intro n _
    exact (native_sameSign_mixed_trace w hu hv (hn n n.property) (hm m m.property)
      g hY).const_mul _
  have he (j : ℕ) : mixedHolomorphicPairing w hu0 g I J a b -
      inner ℂ (CuspTransport.unitary w hu0 (natBandColumn hN (j : ℝ) I a))
        (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
          (bandLaplacian_isSelfAdjoint hN (j : ℝ))
          (CorrectedBound.completeSameSignProfile hN (j : ℝ) g hY)
          (natBandColumn hN (j : ℝ) J b)) =
      ∑ m : I, ∑ n : J, f j m n := by
    rw [natBandColumn_eq_radial_sum hN _ I a hm, natBandColumn_eq_radial_sum hN _ J b hn]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold mixedHolomorphicPairing
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [f]
    rw [mixedMaass_eq_profile_of_support w hu0 hv (j : ℝ)
      (hn n n.property) (hm m m.property) g hY
      (hsupportI (j : ℝ) m m.property) (hsupportJ (j : ℝ) n n.property)]
    simp only [starRingEnd_apply]
    ring
  simpa only [← he] using ht

end

end Erdos287.ClassicalDI.CorrectedBound
