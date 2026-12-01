import Erdos287.ClassicalDI.IntervalMean.InitialProduct
import Erdos287.ClassicalDI.IntervalMean.InitialRectangleBridge
import Erdos287.ClassicalDI.IntervalMean.InitialArithmetic
import Erdos287.ClassicalDI.IntervalMean.SmoothMean
import Erdos287.ClassicalDI.IntervalMean.IntervalFacts

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Finset SpectralProbe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem norm_sourceGeometry_initial_Icc {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {A B : ℤ} (hab : A≤B) (hIP : InWindow (Icc A B) P)
    (hn : ∀ n∈Icc A B,0<n) :
    ‖sourceGeometry hY L (Icc A B) (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
  let M := (Icc A B).card
  let K := initialModulus P Y
  have hK : 0<K := initialModulus_pos hP hY
  have hbox := Icc_rectangle_dyadic (zero_lt_one.trans_le hP) hab hIP
  have hm := complete_smooth_rectangle_mean (zero_lt_one.trans_le hY) hK hbox.1 hbox.1 M M hbox.2 hbox.2
  have hg := norm_sourceGeometry_le_product_divisors (zero_lt_one.trans_le hL)
    (zero_lt_one.trans_le hP) hY (Icc A B) hn hIP
  simp only [physicalRectangle_Icc_eq_smoothRectangle] at hg
  have hstart : ‖sourceGeometry hY L (Icc A B) (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (10 : ℝ)^15*rectangleBudget K M M := hg.trans hm
  have hM : (M : ℝ)≤2*P := interval_card_le hP ⟨A,B,rfl⟩ hIP
  calc
    _ ≤ (10 : ℝ)^15*(4*(divisorMaximum K : ℝ)*(divisorMaximum (5*K^2) : ℝ)*
        ((M : ℝ)*M+K)*(1+Real.log K)^2) :=
      hstart.trans (mul_le_mul_of_nonneg_left (rectangleBudget_bound hK M M) (by positivity))
    _ ≤ _ := initial_rectangle_budget_absorption hL hP hY hM

theorem norm_sourceGeometry_initial {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n) :
    ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
  obtain ⟨A,B,rfl⟩ := hI
  by_cases hab : A≤B
  · exact norm_sourceGeometry_initial_Icc hL hP hY hab hIP hn
  · have he : Icc A B=∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    have hz : sourceGeometry hY L (Icc A B) (fun _=>1) (fun n hnI => (hn n hnI).ne')=0 := by
      unfold sourceGeometry physicalBilinear
      apply Finset.sum_eq_zero
      intro l hl
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro n hnI
      have hh := Finset.mem_Icc.mp n.property
      omega
    rw [hz,norm_zero]
    have hC := initialConstant_pos
    positivity

end
end Erdos287.ClassicalDI.IntervalMean
