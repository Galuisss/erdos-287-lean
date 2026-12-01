import Erdos287.ClassicalDI.CorrectedBound.Gain
import Erdos287.ClassicalDI.CorrectedBound.ColumnMass
import Erdos287.SpectralProbe.CuspSieve
import Erdos287.SpectralProbe.CuspBandMeasure
import Erdos287.SpectralResolution.WeightedCauchy

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def exceptionalColumn {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    Lp ℂ 2 (quotientArea N) :=
  subbandCoefficientVector hN T IntervalMean.exceptionalBand
    IntervalMean.measurableSet_exceptionalBand I a hn0

theorem exceptionalColumn_band {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hT : 1 / 4 ≤ T) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (exceptionalColumn hN T I a hn0) = exceptionalColumn hN T I a hn0 :=
  surfaceSubband_fixed_band hN T IntervalMean.exceptionalBand
    IntervalMean.measurableSet_exceptionalBand (exceptionalBand_subset_window hT) _

/-- Weighted Cauchy for the actual mixed-cusp columns on the full classical exceptional band. -/
theorem exceptional_pairing_bound {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y L V Cgeo : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y) (hL : 0 < L)
    (hlevel : L ≤ (u * v : ℕ))
    (hscale : Y ^ 2 * P * Q = Cgeo ^ 2 * V * L)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (f : C(spectrum ℝ (bandLaplacian (Nat.mul_pos hu hv) T), ℂ))
    {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian (Nat.mul_pos hu hv) T),
      r.val ∈ IntervalMean.exceptionalBand →
        ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ
      (CuspTransport.unitary w hu (exceptionalColumn (Nat.mul_pos hu hv) T I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T) f
        (exceptionalColumn (Nat.mul_pos hu hv) T J b hm0))‖ ^ 2 ≤
      (C * classicalGain L V Cgeo) ^ 2 *
        IntervalMean.surfaceMass (Nat.mul_pos hu hv) (L ^ 2 / P) I a hn0 *
        (100000000 * (1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  let M := bandLaplacian hN T
  let hM := bandLaplacian_isSelfAdjoint hN T
  let Z := L ^ 2 / P
  have hZ : 0 < Z := div_pos (sq_pos_of_pos hL) hP
  let x := CuspTransport.unitary w hu (exceptionalColumn hN T I a hn0)
  let y := exceptionalColumn hN T J b hm0
  let s := exceptionalHalfGrowthProfile M Z hZ
  let t := exceptionalRootWeight M (u * v) Q
  let G := classicalGain L V Cgeo
  have hmem := bandScalarMeasure_fixed_projection_ae hN T hM y
    (exceptionalColumn_band hN T hT J b hm0) IntervalMean.exceptionalBand
    IntervalMean.measurableSet_exceptionalBand
    (surfaceSpectralProjection_idempotent hN _ _ _)
  have hpt : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ (C * G) * s r * t r := by
    filter_upwards [hmem] with r hr
    have hpar := IntervalMean.exceptionalBand_parameter hr
    have hbal := exceptional_growth_balance hL hP hQ hY hlevel hpar.1 hpar.2 hscale
    have hh := (hpoint r hr).trans (mul_le_mul_of_nonneg_left hbal hC)
    convert hh using 1
    dsimp only [s, t, G, Z, exceptionalHalfGrowthProfile, exceptionalRootWeight,
      ContinuousMap.coe_mk]
    ring
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t
    (fun r => Real.rpow_pos_of_pos hZ _) x y hpt
  have hmu := band_scalarMeasure_unitary w hu hv T hM
    (exceptionalColumn hN T I a hn0) (exceptionalColumn_band hN T hT I a hn0)
  change scalarMeasure M hM
      (CuspTransport.unitary w hu (exceptionalColumn hN T I a hn0)) =
    scalarMeasure M hM (exceptionalColumn hN T I a hn0) at hmu
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM x) =
      IntervalMean.surfaceMass hN Z I a hn0 := by
    change (∫ r, s r ^ 2 ∂scalarMeasure M hM
      (CuspTransport.unitary w hu (exceptionalColumn hN T I a hn0))) = _
    rw [hmu]
    simp_rw [show ∀ r, s r ^ 2 = exceptionalGrowthProfile M Z hZ r from
      exceptionalHalfGrowthProfile_sq M Z hZ]
    exact spectral_growth_mass_eq hN T hT hZ I a hn0
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM y) ≤
      100000000 * (1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2 := by
    simp_rw [show ∀ r, t r ^ 2 = exceptionalWeightProfile M (u * v) Q r from
      exceptionalRootWeight_sq M (u * v) Q]
    exact fixed_spectral_mass_bound hN T hT J b hQ hm0 hmQ
  rw [ha] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (sq_nonneg (C * G)) (IntervalMean.surfaceMass_nonneg hN hZ.le I a hn0)))

end

end Erdos287.ClassicalDI.CorrectedBound
