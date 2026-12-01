import Erdos287.ClassicalDI.IntervalMean.InitialSourceBound
import Erdos287.ClassicalDI.IntervalMean.Exchange.Source
import Erdos287.ClassicalDI.IntervalMean.Envelope

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set Finset SpectralProbe BesselTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem interval_mean_initial_bound {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) :
    mean L Y I (fun _=>1) (nonzero_of_inWindow (zero_lt_one.trans_le hP) hIP) ≤
      initialConstant*(2*L*P*Y)^epsilon*P*(L+P+Y) := by
  let A := ExchangeBudget.coefficientMass I (fun _=>1)
  let R := (2*L*P*Y)^epsilon
  let F := 1+Real.log (2*Y)
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := zero_lt_one.trans_le hY
  have he := epsilon_pos
  have hC := initialConstant_pos
  have hR : 0≤R := by dsimp [R]; positivity
  have hA : 0≤A := ExchangeBudget.coefficientMass_nonneg I _
  have hAm : A≤2*P := interval_coefficientMass_le hP hI hIP
  have hF : 0≤F := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y)
    dsimp [F]; linarith
  have hn (n : ℤ) (hnI : n∈I) : 0<n := by exact_mod_cast hP0.trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n∈I) : (n.natAbs : ℝ)≤2*P := by
    rw [Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hm := mean_le_source_geometry hL0 hP0 hY I hn hnP
  have hg := norm_sourceGeometry_initial hL hP hY hI hIP hn
  have ho : 16*(1000000000000000*Real.exp 301200*F*(L+P)*A) ≤
      (initialConstant/2)*R*P*(L+P+Y) := initial_ordinary_budget_absorption hL hP hY hA hAm
  have hgeo : 16*‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (initialConstant/2)*R*P*(L+P+Y) := by
    calc
      _ ≤ 16*((initialConstant/32)*R*P*(P+Y)) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = (initialConstant/2)*R*P*(P+Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ 16*(1000000000000000*Real.exp 301200*F*(L+P)*A+
        ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖) := hm
    _ = 16*(1000000000000000*Real.exp 301200*F*(L+P)*A)+
        16*‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ := mul_add _ _ _
    _ ≤ (initialConstant/2)*R*P*(L+P+Y)+(initialConstant/2)*R*P*(L+P+Y) := add_le_add ho hgeo
    _ = _ := by dsimp [R]; ring

/-- The classical initial interval estimate, produced by the full complete rectangle mean. -/
theorem interval_initial_bound {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y) :
    intervalSup L Y P (zero_lt_one.trans_le hY) ≤
      initialConstant*(2*L*P*Y)^epsilon*P*(L+P+Y) := by
  apply intervalSup_le L Y (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP)
  intro I hI hIP
  exact interval_mean_initial_bound hL hP hY hI hIP

end
end Erdos287.ClassicalDI.IntervalMean
