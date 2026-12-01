import Erdos287.DoubleHeight.GeometricTensor
import Erdos287.MaassPoincare.KloostermanReality

/-! Actual simultaneous sign reversal of the complete finite phases and double-height geometry. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set DoubleHeight MaassPoincare
open scoped Topology ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem kloostermanSum_neg_neg (q : ℕ) [NeZero q] (n m : ℤ) :
    kloostermanSum q (-n) (-m) = kloostermanSum q n m := by
  classical
  rw [← star_kloostermanSum q n m]
  simp only [kloostermanSum]
  change (∑ a : (ZMod q)ˣ, ZMod.stdAddChar (((-n : ℤ) : ZMod q) * (a : ZMod q) +
    ((-m : ℤ) : ZMod q) * (↑a⁻¹ : ZMod q))) =
      (starRingEnd ℂ) (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q) +
        (m : ZMod q) * (↑a⁻¹ : ZMod q)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change ZMod.stdAddChar (((-n : ℤ) : ZMod q) * (a : ZMod q) +
    ((-m : ℤ) : ZMod q) * (↑a⁻¹ : ZMod q)) =
      star (ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q) + (m : ZMod q) * (↑a⁻¹ : ZMod q)))
  rw [star_stdAddChar]
  congr 1
  push_cast
  ring

theorem mixedKloostermanSum_neg_neg {u v : ℕ} (q : MixedModulus u v) (n m : ℤ) :
    mixedKloostermanSum q (-n) (-m) = mixedKloostermanSum q n m := by
  simp only [mixedKloostermanSum, neg_mul, kloostermanSum_neg_neg]

lemma doubleGeometricKernel_neg_neg (B : SchwartzMap Plane ℂ) (α β x : ℝ) (p : ℝ × ℝ) :
    doubleGeometricKernel B (-α) (-β) x p = doubleGeometricKernel B α β x (p.1, -p.2) := by
  simp only [doubleGeometricKernel, neg_sq, neg_mul, mul_neg, ← neg_add,
    Prod.fst, Prod.snd]

/-- The genuine full geometric kernel is unchanged by simultaneous frequency reversal. -/
theorem doubleGeometricProfile_neg_neg (B : SchwartzMap Plane ℂ) (α β x : ℝ) :
    doubleGeometricProfile B (-α) (-β) x = doubleGeometricProfile B α β x := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have hm : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  unfold doubleGeometricProfile
  simp_rw [doubleGeometricKernel_neg_neg]
  exact hm.integral_comp e.measurableEmbedding (doubleGeometricKernel B α β x)

end

end Erdos287.KuznetsovRadial
