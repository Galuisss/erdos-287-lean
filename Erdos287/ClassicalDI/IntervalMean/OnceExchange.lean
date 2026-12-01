import Erdos287.ClassicalDI.IntervalMean.Exchange.GeometryBound
import Erdos287.ClassicalDI.IntervalMean.IntervalFacts

/-! One actual modulus exchange for the classical Selberg interval mean. -/

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem interval_mean_once_exchange {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) :
    mean L Y I (fun _=>1) (nonzero_of_inWindow (zero_lt_one.trans_le hP) hIP) ≤
      exchangeConstant*(1+Real.log (2*Y))*
        ((L+P+P*Y/L)*P+exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)) := by
  let A := ExchangeBudget.coefficientMass I (fun _=>1)
  let C := P*Y/L
  let X := exchangeIntervalSup C Y P (zero_lt_one.trans_le hY)
  let F := 1+Real.log (2*Y)
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := zero_lt_one.trans_le hY
  have hC : 0 < C := by dsimp [C]; positivity
  have hX : 0 ≤ X := exchangeIntervalSup_nonneg _ _ _ _
  have hA : 0 ≤ A := ExchangeBudget.coefficientMass_nonneg I _
  have hAm : A≤2*P := interval_coefficientMass_le hP hI hIP
  have hF : 0 ≤ F := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y)
    dsimp [F]; linarith
  have hn (n : ℤ) (hnI : n∈I) : 0<n := by exact_mod_cast hP0.trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n∈I) : (n.natAbs : ℝ)≤2*P := by
    rw [Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hm := mean_le_source_geometry hL0 hP0 hY I hn hnP
  have hg := norm_sourceGeometry_le_exchange hL0 hP0 hY hI hIP hn hnP
  have hsrc : 1000000000000000*Real.exp 301200*F*(L+P)*A ≤
      Real.exp 600000*F*(L+P)*A := by
    apply mul_le_mul_of_nonneg_right _ hA
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hF
    convert numerical_source_coefficient using 1 <;> norm_num
  have hpoly : (L+P)*A+((C+P)*A+X) ≤4*((L+P+C)*P+X) := by
    calc
      _ = (L+2*P+C)*A+X := by ring
      _ ≤ (2*(L+P+C))*(2*P)+X := by
        gcongr
        linarith
      _ ≤ _ := by nlinarith
  calc
    _ ≤ 16*(1000000000000000*Real.exp 301200*F*(L+P)*A+
        ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖) := hm
    _ ≤ 16*(Real.exp 600000*F*(L+P)*A+Real.exp 600000*F*((C+P)*A+X)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hsrc hg) (by norm_num)
    _ = (16*Real.exp 600000*F)*((L+P)*A+((C+P)*A+X)) := by ring
    _ ≤ (16*Real.exp 600000*F)*(4*((L+P+C)*P+X)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (64*Real.exp 600000)*F*((L+P+C)*P+X) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right numerical_once_exchange_coefficient hF

/-- The finite interval maximum after one genuine same-sign modulus exchange. -/
theorem interval_once_exchange {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    intervalSup L Y P (zero_lt_one.trans_le hY) ≤
      exchangeConstant*(1+Real.log (2*Y))*
        ((L+P+P*Y/L)*P+exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)) := by
  apply intervalSup_le L Y (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP)
  intro I hI hIP
  exact interval_mean_once_exchange hL hP hY hI hIP

end
end Erdos287.ClassicalDI.IntervalMean
