import Erdos287.KuznetsovRadial.WhittakerProfile

noncomputable section

open Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

/-- The common genuine small physical argument used for the two-Cauchy-data normalization. -/
def radialBaseHeight (a : ℝ) : ℝ := 1 / (8 * a)

lemma radialBaseHeight_pos {a : ℝ} (ha : 0 < a) : 0 < radialBaseHeight a := by
  unfold radialBaseHeight
  positivity

lemma radialBaseHeight_argument {a : ℝ} (ha : 0 < a) : a * radialBaseHeight a = 1 / 8 := by
  unfold radialBaseHeight
  field_simp

/-- The actual Cauchy-data denominator of the native radial K solution. -/
def cauchyDenominatorProfile (p : C(KSpace, ℝ)) (a : ℝ) : C(KSpace, ℝ) :=
  whittakerProfile p a (radialBaseHeight a) ^ 2 + whittakerFirstProfile p a (radialBaseHeight a) ^ 2

/-- Genuine K and K' never simultaneously vanish on the real spectral line. The real-order part
uses positivity, and the imaginary-order part uses the native K/I Wronskian. -/
theorem cauchyDenominatorProfile_pos (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a) (r : KSpace) :
    0 < cauchyDenominatorProfile p a r := by
  let y := radialBaseHeight a
  have hy : 0 < y := radialBaseHeight_pos ha
  have hay : a * y = 1 / 8 := radialBaseHeight_argument ha
  have hpow : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
  have hx : (0 : ℝ) < 1 / 8 := by norm_num
  by_contra hpos
  have hden : (whittakerProfile p a y r) ^ 2 + (whittakerFirstProfile p a y r) ^ 2 ≤ 0 := by
    simpa only [cauchyDenominatorProfile, ContinuousMap.add_apply, ContinuousMap.pow_apply, y] using not_lt.mp hpos
  have hw : whittakerProfile p a y r = 0 := by nlinarith [sq_nonneg (whittakerFirstProfile p a y r)]
  have hwp : whittakerFirstProfile p a y r = 0 := by nlinarith [sq_nonneg (whittakerProfile p a y r)]
  have hk : kProfile p (1 / 8) r = 0 := by
    change y ^ (1 / 2 : ℝ) * kProfile p (a * y) r = 0 at hw
    rw [hay] at hw
    exact (mul_eq_zero.mp hw).resolve_left hpow.ne'
  have hkp : kFirstProfile p (1 / 8) r = 0 := by
    change y ^ (1 / 2 : ℝ) * ((1 / (2 * y)) * kProfile p (a * y) r + a * kFirstProfile p (a * y) r) = 0 at hwp
    rw [hay, hk, mul_zero, zero_add] at hwp
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hwp).resolve_left hpow.ne')).resolve_left ha.ne'
  rcases le_total (p r) (1 / 4) with hr | hr
  · have hKpos : 0 < (BesselTransform.K (spectralOrder (p r)) (1 / 8)).re := by
      rw [spectralOrder_of_le hr, BesselTransform.K_ofReal]
      exact SpectralKernel.K_pos _ hx
    rw [← kProfile_apply p hx r, hk] at hKpos
    exact (lt_irrefl 0) hKpos
  · have hν : spectralOrder (p r) ∈ BesselConnection.orderStrip := by
      rw [spectralOrder_of_ge hr]
      simp only [BesselConnection.orderStrip, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero]
      norm_num
    have hK : BesselTransform.K (spectralOrder (p r)) (1 / 8) = 0 := by
      rw [← K_spectralOrder_real, ← kProfile_apply p hx r, hk, Complex.ofReal_zero]
    have hKp : BesselConnection.firstDerivative (spectralOrder (p r)) (1 / 8) = 0 := by
      rw [← KFirst_spectralOrder_real, ← kFirstProfile_apply p hx r, hkp, Complex.ofReal_zero]
    have hW := BesselConnection.wronskian_K_I hν hx (by norm_num : (1 / 8 : ℝ) < 1 / 4)
    simp only [BesselConnection.wronskian, hK, hKp, zero_mul, sub_self, mul_zero] at hW
    norm_num at hW

/-- The genuine continuous reciprocal of the positive two-Cauchy-data denominator. -/
def cauchyInverseProfile (p : C(KSpace, ℝ)) (a : ℝ) (ha : 0 < a) : C(KSpace, ℝ) where
  toFun r := (cauchyDenominatorProfile p a r)⁻¹
  continuous_toFun := (cauchyDenominatorProfile p a).continuous.inv₀
    (fun r => (cauchyDenominatorProfile_pos p ha r).ne')

lemma cauchyInverse_mul_denominator (p : C(KSpace, ℝ)) (a : ℝ) (ha : 0 < a) :
    cauchyInverseProfile p a ha * cauchyDenominatorProfile p a = 1 := by
  ext r
  exact inv_mul_cancel₀ (cauchyDenominatorProfile_pos p ha r).ne'

end Erdos287.KuznetsovRadial
