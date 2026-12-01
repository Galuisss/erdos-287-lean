import Erdos287.ClassicalDI.SharedShort.MappedFamily
import Erdos287.ClassicalDI.SharedShort.Geometry
import Erdos287.ClassicalDI.CorrectedBound.Closed

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment CorrectedBound Payment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Physical dyadic lengths of an original mapped coefficient family. -/
structure ShellGeometry (x : ℝ) (g : MappedFamilyData x) where
  U : ℝ
  v : ℝ
  W : ℝ
  D : ℝ
  C : ℝ
  R : ℝ
  b : ℝ
  U_lower : 1 < U
  v_lower : 1 ≤ v
  W_lower : 1 ≤ W
  D_lower : 1 ≤ D
  C_lower : 1 ≤ C
  R_nonneg : 0 ≤ R
  b_lower : 1 ≤ b
  U_upper : U ≤ x ^ (3 : ℕ)
  v_upper : v ≤ x ^ (3 : ℕ)
  W_upper : W ≤ x ^ (3 : ℕ)
  D_upper : D ≤ x ^ (3 : ℕ)
  C_upper : C ≤ x ^ (3 : ℕ)
  level_upper : 4 * (U * v) ≤ x ^ (3 : ℕ)
  W_level : W ≤ U * v
  C_DU : C ≤ D * U
  U_model : U ≤ b * g.Q * (g.V : ℝ) ^ 2
  v_model : v ≤ b * g.Q
  D_model : D ≤ b * R
  C_model : C ≤ b * R * g.V
  completion_level : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x v C D) + 1),
    secondHWindowScale j ≤ U * v
  radial_lower : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x v C D) + 1),
    100 * Real.exp 6 ≤ sourceWindowY U v C (secondHWindowScale j) W
  radial_upper : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x v C D) + 1),
    sourceWindowY U v C (secondHWindowScale j) W ≤ x ^ (3 : ℕ)

namespace ShellGeometry
variable {x : ℝ} {g : MappedFamilyData x} (s : ShellGeometry x g)

def source (G : ℝ) (negativeW : Bool) : ℂ :=
  sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
    (DICutoff.schwartzPhi DICutoff.order) s.D s.C
    (typeISecondWindowPNats s.U) (typeISecondWindowPNats s.v)
    (sharedShortSignedWindow negativeW s.W) (typeISecondCompactPNats s.C)
    (fun u v w => g.B G u v w)

theorem square_bound (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (G : ℝ) (hG : 1 ≤ G) (hGsq : G ^ 2 ≤ x ^ IntervalMean.v) (negativeW : Bool) :
    ‖s.source G negativeW‖ ^ 2 ≤
      (5 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 20 * IntervalMean.v) * s.b ^ 6) *
        typeIISpectralShape g.Q s.R g.V * g.massScale := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hCsp := Threshold.spectralConstant_pos
  have hR0 := s.R_nonneg
  have hQ : (1 : ℝ) ≤ g.Q := by exact_mod_cast g.Q_pos
  have hV : (1 : ℝ) ≤ g.V := by exact_mod_cast g.V_pos
  have hU0 : 0 ≤ s.U := (zero_lt_one.trans s.U_lower).le
  have hv0 : 0 ≤ s.v := zero_le_one.trans s.v_lower
  have hD0 : 0 ≤ s.D := zero_le_one.trans s.D_lower
  have hC0 : 0 ≤ s.C := zero_le_one.trans s.C_lower
  have hW0 : 0 ≤ s.W := zero_le_one.trans s.W_lower
  have hK0 := correctedKSq_nonneg hU0 hv0 hW0 hC0 hD0
  have hK := correctedKSq_native_geometry s.b_lower hQ s.R_nonneg hV
    hU0 hv0 hD0 hC0 hW0 s.U_model s.v_model s.D_model s.C_model s.W_level s.C_DU
  have hMass := g.coefficientMass_bound hx G hG hGsq
    (typeISecondWindowPNats s.U) (typeISecondWindowPNats s.v) (sharedShortSignedWindow negativeW s.W)
  have hb := physical_classical_bound_M0 hx s.U_lower s.v_lower s.W_lower s.W_level
    s.D_lower s.D_upper s.C_lower s.C_upper s.U_upper s.v_upper s.W_upper
    s.level_upper negativeW (g.B G) s.completion_level s.radial_lower s.radial_upper
  apply hb.trans
  calc
    _ ≤ (Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega)) *
        (5 * s.b ^ 6 * typeIISpectralShape g.Q s.R g.V) *
          (x ^ (10 * IntervalMean.v) * g.massScale) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) hMass
        (DITail.coefficientMass_nonneg _ _ _ _) (by
          apply mul_nonneg (by positivity)
          unfold typeIISpectralShape
          positivity)
    _ = _ := by
      have homega : DITail.omega = IntervalMean.v := by rfl
      rw [homega]
      have he : x ^ (30 * IntervalMean.d + 10 * IntervalMean.v) * x ^ (10 * IntervalMean.v) =
          x ^ (30 * IntervalMean.d + 20 * IntervalMean.v) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      calc
        _ = (5 * Threshold.spectralConstant * s.b ^ 6 * typeIISpectralShape g.Q s.R g.V * g.massScale) *
            (x ^ (30 * IntervalMean.d + 10 * IntervalMean.v) * x ^ (10 * IntervalMean.v)) := by ring
        _ = _ := by rw [he]; ring


theorem norm_bound (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (G : ℝ) (hG : 1 ≤ G) (hGsq : G ^ 2 ≤ x ^ IntervalMean.v) (negativeW : Bool) :
    ‖s.source G negativeW‖ ≤
      Real.sqrt (5 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 20 * IntervalMean.v) * s.b ^ 6) *
        spectralSource g.Q s.R g.V g.Y := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hCsp := Threshold.spectralConstant_pos
  have hR0 := s.R_nonneg
  have hQ : (0 : ℝ) < g.Q := by exact_mod_cast g.Q_pos
  have hV : (0 : ℝ) ≤ g.V := Nat.cast_nonneg _
  have hY : (0 : ℝ) ≤ g.Y := Nat.cast_nonneg _
  let F := 5 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 20 * IntervalMean.v) * s.b ^ 6
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hb := s.square_bound hx G hG hGsq negativeW
  have hshape := spectralShape_mass_le_square hQ s.R_nonneg hV hY
  have hh := mul_le_mul_of_nonneg_left hshape hF
  have hsq : ‖s.source G negativeW‖ ^ 2 ≤ (Real.sqrt F * spectralSource g.Q s.R g.V g.Y) ^ 2 := by
    apply hb.trans
    rw [mul_pow, Real.sq_sqrt hF]
    convert hh using 1 <;> unfold MappedFamilyData.massScale <;> ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by
    unfold spectralSource; positivity))).mp hsq

theorem actual_norm_bound (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (negativeW : Bool) :
    ‖s.source (overlapCutoff x) negativeW‖ ≤
      Real.sqrt (5 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 20 * IntervalMean.v) * s.b ^ 6) *
        spectralSource g.Q s.R g.V g.Y :=
  s.norm_bound hx _ (overlapCutoff_one_le hx) (overlapCutoff_sq_le hx) negativeW

end ShellGeometry
end
end Erdos287.ClassicalDI.SharedShort
