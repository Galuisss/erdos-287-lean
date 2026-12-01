import Erdos287.ClassicalDI.CorrectedBound.NativeSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SignedPhysicalFrequency
import Erdos287.DITail.Coefficients

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIBilinear DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem jointSignedCoefficient_energy_le (U V Q : ℝ) (negativeW : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) :
    columnEnergy Q (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) ≤
      DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
        (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) := by
  let e (q : coprimeDyadicPairs U V) : ℕ+ × ℕ+ :=
    (⟨q.val.val.1, coprimePair_left_pos q⟩, ⟨q.val.val.2, coprimePair_right_pos q⟩)
  have he : Set.InjOn e (↑(univ : Finset (coprimeDyadicPairs U V))) := by
    intro q _ r _ h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun p : ℕ+ × ℕ+ => (p.1 : ℕ)) h
    · exact congrArg (fun p : ℕ+ × ℕ+ => (p.2 : ℕ)) h
  have ht : (univ.image e) ⊆ typeISecondWindowPNats U ×ˢ typeISecondWindowPNats V := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_subtype.mpr (mem_product.mp q.val.property).1,
      mem_subtype.mpr (mem_product.mp q.val.property).2⟩
  have hh := sum_le_sum_of_injOn
    (f := fun q : coprimeDyadicPairs U V =>
      ∑ n ∈ frequencyWindow Q, ‖B q.val.val.1 q.val.val.2 (typeIFirstSignedFrequency negativeW n)‖ ^ 2)
    (g := fun p : ℕ+ × ℕ+ => ∑ w ∈ sharedShortSignedWindow negativeW Q, ‖B p.1 p.2 w‖ ^ 2)
    e he ht (fun q _ => by rw [sharedShortSignedWindow_sum]; exact le_rfl)
    (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  simpa only [columnEnergy, sharedShortJointSignedCoefficient, DITail.coefficientMass,
    sum_product] using hh

theorem physical_signed_source_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖sharedShortJointSignedBlock D C P Q U V negativeH negativeW B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
            (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)) (by positivity) := by
  rw [sharedShort_joint_signed_dictionary]
  apply (fullSwitch_source_bound hU hV hD hC hP hQ hY hscale negativeH
    (Bool.xor negativeH negativeW) _ hF hdiv).trans
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (fixedSourceCost_nonneg _ _ _))
  exact sourceGeometryBudget_mono_energy (zero_lt_one.trans hU) hV hP hQ hD.le
    (typeISecondCSource_window_one hY) (by positivity)
    (jointSignedCoefficient_energy_le U V Q negativeW B)

end

end Erdos287.ClassicalDI.CorrectedBound
