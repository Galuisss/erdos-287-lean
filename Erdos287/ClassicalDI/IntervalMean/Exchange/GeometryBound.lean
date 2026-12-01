import Erdos287.ClassicalDI.IntervalMean.Exchange.Pointwise
import Erdos287.ClassicalDI.IntervalMean.Exchange.Numbers

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem norm_sourceGeometry_le_exchange {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n)
    (hnP : ∀ n∈I,(n.natAbs : ℝ)≤2*P) :
    ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      Real.exp 600000*(1+Real.log (2*Y))*
        ((P*Y/L+P)*ExchangeBudget.coefficientMass I (fun _=>1)+
          exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)) := by
  let A := ExchangeBudget.coefficientMass I (fun _=>1)
  let X := exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)
  let F := 1+Real.log (2*Y)
  let B := 10000000000000000000000*Real.exp 301200*F*(P*Y/L+P)*A
  let D := 36*Real.exp 200*F*10000000000000000*X
  have hA : 0 ≤ A := ExchangeBudget.coefficientMass_nonneg I _
  have hX : 0 ≤ X := exchangeIntervalSup_nonneg _ _ _ _
  have hF : 0 ≤ F := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y)
    dsimp [F]; linarith
  have hCY : 0 < P*Y/L := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hi := geometryExchangeIntegrand_integrable (P:=P) hL hY I (fun _=>1) hn
  have hb := Tests.levelFourierDensity_sixth_integrable.const_mul B
  have hd := Tests.levelFourierDensity_eighth_integrable.const_mul D
  rw [sourceGeometry_eq_mellin hL hP hY I (fun _=>1) hn
    (fun n hnI => (hIP n hnI).1) (fun n hnI => (hIP n hnI).2)]
  calc
    _ ≤ ∫ s : ℝ, ‖geometryExchangeIntegrand hY L P I (fun _=>1) (fun n hnI => (hn n hnI).ne') s‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, B*((1+|s|)^6*‖Tests.levelFourierDensity s‖)+
        D*((1+|s|)^8*‖Tests.levelFourierDensity s‖) :=
      integral_mono hi.norm (hb.add hd) (norm_geometryExchangeIntegrand_le hL hP hY hI hIP hn hnP)
    _ = B*(∫ s : ℝ,(1+|s|)^6*‖Tests.levelFourierDensity s‖)+
        D*(∫ s : ℝ,(1+|s|)^8*‖Tests.levelFourierDensity s‖) := by
      rw [integral_add hb hd,integral_const_mul,integral_const_mul]
    _ ≤ B*(10 : ℝ)^30+D*(10 : ℝ)^35 := by
      have hs : (∫ s : ℝ,(1+|s|)^6*‖Tests.levelFourierDensity s‖)≤(10 : ℝ)^30 := by
        convert Tests.levelFourierDensity_sixth_moment_le using 1 <;> norm_num
      exact add_le_add (mul_le_mul_of_nonneg_left hs hB)
        (mul_le_mul_of_nonneg_left Tests.levelFourierDensity_eighth_moment_le hD)
    _ = ((10 : ℝ)^52*Real.exp 301200)*F*(P*Y/L+P)*A+
        ((36*Real.exp 200*(10 : ℝ)^16)*(10 : ℝ)^35)*F*X := by dsimp [B,D]; ring
    _ ≤ Real.exp 600000*F*(P*Y/L+P)*A+Real.exp 600000*F*X := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right numerical_ordinary_coefficient hF)
            (by positivity)) hA
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right numerical_exceptional_coefficient hF) hX
    _ = _ := by dsimp [F,A,X]; ring

end
end Erdos287.ClassicalDI.IntervalMean
