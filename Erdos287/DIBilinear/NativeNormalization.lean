import Erdos287.DIBilinear.SameSignAggregate
import Erdos287.DIBilinear.Constants
import Erdos287.KuznetsovRadial.SameSignGeometricSymmetry

/-! Native physical normalization and simultaneous reversal of the two integer frequencies. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DoubleHeight

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem mixedPhysicalGeometricSum_neg_neg {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) :
    mixedPhysicalGeometricSum hu hv (neg_ne_zero.mpr hn) (neg_ne_zero.mpr hm) hl φ =
      mixedPhysicalGeometricSum hu hv hn hm hl φ := by
  have hset : mixedPhysicalModuli hu hv (neg_ne_zero.mpr hn) (neg_ne_zero.mpr hm) hl =
      mixedPhysicalModuli hu hv hn hm hl := by
    ext q
    simp only [mem_mixedPhysicalModuli_iff, mixedPhysicalArgument, Int.natAbs_neg]
  unfold mixedPhysicalGeometricSum
  rw [hset]
  apply Finset.sum_congr rfl
  intro q hq
  rw [mixedKloostermanSum_neg_neg]
  simp only [mixedPhysicalArgument, Int.natAbs_neg]

def mixedOppositeRawGeometry {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) *
    mixedPhysicalGeometricSum hu hv (ne_of_gt (hn n n.property)) (ne_of_lt (hm m m.property))
      (div_pos (Real.exp_pos (-10)) hY) g.physical

theorem mixedOppositeRawGeometry_eq {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    mixedOppositeRawGeometry hu hv I J a b hm hn g hY =
      (Real.pi / 2 : ℝ) • mixedOppositeBilinearGeometry hu hv I J a b hm hn g hY := by
  unfold mixedOppositeRawGeometry mixedOppositeBilinearGeometry
  simp only [Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hmI
  apply Finset.sum_congr rfl
  intro n hnJ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

theorem norm_mixedOppositeRawGeometry_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ‖mixedOppositeRawGeometry hu hv I J a b hm hn g hY‖ ≤
      2 * ‖mixedOppositeBilinearGeometry hu hv I J a b hm hn g hY‖ := by
  rw [mixedOppositeRawGeometry_eq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : Real.pi / 2 ≤ 2) (norm_nonneg _)

lemma eight_sameSignDIEnvelope_bound {Y d : ℝ} (hY : 1 ≤ Y) (hd : 0 ≤ d) :
    8 * sameSignDIEnvelope Y d ≤ Real.exp 304000 * (1 + Real.log (2 * Y)) * d := by
  exact di_envelope_bound hY hd

end
end Erdos287.DIBilinear
