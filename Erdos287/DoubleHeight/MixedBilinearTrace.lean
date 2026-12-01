import Erdos287.DoubleHeight.MixedOppositeTrace

/-! The complete mixed opposite-sign trace for actual finite Fourier coefficient columns. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def mixedOppositeBilinearGeometry {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) * ((2 / Real.pi : ℝ) •
    mixedPhysicalGeometricSum hu hv (ne_of_gt (hn n n.property)) (ne_of_lt (hm m m.property))
      (div_pos (Real.exp_pos (-10)) hY) g.physical)

theorem native_opposite_mixed_bilinear_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandCoefficientVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) I a (fun m hmI => ne_of_lt (hm m hmI))))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (oppositeRegularProfile (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) g)
        (bandCoefficientVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) J b (fun n hnJ => ne_of_gt (hn n hnJ))))) atTop
      (𝓝 (mixedOppositeBilinearGeometry (by omega : 0 < u) hv I J a b hm hn g hY)) := by
  let hu0 : 0 < u := by omega
  let hN := Nat.mul_pos hu0 hv
  let f : ℕ → I → J → ℂ := fun j m n => (star (a m) * b n) *
    inner ℂ (CuspTransport.unitary w hu0
      (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt (hm m m.property))))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt (hn n n.property))))
  have ht : Tendsto (fun j => ∑ m : I, ∑ n : J, f j m n) atTop
      (𝓝 (mixedOppositeBilinearGeometry hu0 hv I J a b hm hn g hY)) := by
    apply tendsto_finsetSum
    intro m hmI
    apply tendsto_finsetSum
    intro n hnJ
    exact (native_opposite_mixed_trace w hu hv (hn n n.property) (hm m m.property) g hY).const_mul _
  have he (j : ℕ) : inner ℂ
      (CuspTransport.unitary w hu0 (bandCoefficientVector hN (j : ℝ) I a (fun m hmI => ne_of_lt (hm m hmI))))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandCoefficientVector hN (j : ℝ) J b (fun n hnJ => ne_of_gt (hn n hnJ)))) =
      ∑ m : I, ∑ n : J, f j m n := by
    simp only [bandCoefficientVector, map_sum, map_smul, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, f]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hmI
    apply Finset.sum_congr rfl
    intro n hnJ
    simp only [starRingEnd_apply]
    ac_rfl
  simpa only [← he] using ht

end
end Erdos287.DoubleHeight
