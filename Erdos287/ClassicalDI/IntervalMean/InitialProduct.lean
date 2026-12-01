import Erdos287.ClassicalDI.IntervalMean.InitialGeometry

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set Finset SpectralProbe
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Repeated product levels carry their genuine divisor multiplicity. -/
theorem norm_sourceGeometry_le_product_divisors {L P Y : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y) (I : Finset ℤ)
    (hn : ∀ n∈I,0<n) (hIP : InWindow I P) :
    ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      ∑ q∈positiveLevelRange ⌈1000000*(P*Y)⌉₊,
        ((q : ℕ).divisors.card : ℝ)*‖physicalRectangle q Y I‖ := by
  rw [sourceGeometry_eq_rectangles hL hP hY I hn hIP]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p∈(positiveLevelRange ⌊9*L⌋₊) ×ˢ sourceExchangeLevels L P Y,
        ‖physicalRectangle (p.1*p.2) Y I‖ := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul,Tests.levelWeight,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Tests.levelWeightReal_bounds _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (Tests.levelWeightReal_bounds _).2
    _ ≤ _ := TwoExchange.sum_product_levels_le_divisors _ _ _
      (fun q=>‖physicalRectangle q Y I‖)
      (source_product_moduli_bound hL hP (zero_lt_one.trans_le hY)) (fun _ _=>norm_nonneg _)

end
end Erdos287.ClassicalDI.IntervalMean
