import Erdos287.ClassicalDI.Payment.Exponents
import Erdos287.ClassicalDI.SharedShort.SecondGeometry
import Erdos287.ClassicalDI.TypeI.SecondSource

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset Erdos287.PairPrimeMoment CorrectedBound

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

abbrev scaleSlack : ℝ := Payment.dyadicSlack

structure PhysicalScales (x θ ξ ρ m : ℝ) where
  U : ℝ
  V : ℝ
  C : ℝ
  D : ℝ
  T : ℝ
  unit_lower : 1 < U
  determinant_lower : 1 ≤ T
  unit_lo : x ^ (θ - scaleSlack) ≤ U
  unit_hi : U ≤ x ^ (θ + scaleSlack)
  modulus_lo : x ^ (2 * ρ - scaleSlack) ≤ V
  modulus_hi : V ≤ x ^ (2 * ρ + scaleSlack)
  short_lo : x ^ (ξ - ρ - scaleSlack) ≤ C
  short_hi : C ≤ x ^ (ξ - ρ + scaleSlack)
  free_lo : x ^ (1 - m - scaleSlack) ≤ D
  free_hi : D ≤ x ^ (1 - m + scaleSlack)
  determinant_hi : T ≤ x ^ (ρ + max 0 (θ + ξ - m) + scaleSlack)

theorem physical_exponents {θ ξ ρ m : ℝ} (h : Payment.TypeIRegion θ ξ ρ m)
    (hm : m ≤ θ + ξ + 1 / 100) :
    0 ≤ 2 * ρ - scaleSlack ∧ 0 ≤ 1 - m - scaleSlack ∧
      1 / 10000 ≤ ξ - ρ - scaleSlack ∧
      θ + scaleSlack ≤ 1 ∧ 2 * ρ + scaleSlack ≤ 1 ∧
      ξ - ρ + scaleSlack ≤ 1 ∧ 1 - m + scaleSlack ≤ 1 ∧
      θ + 2 * ρ + 2 * scaleSlack ≤ 1 ∧
      spectralLoss + DITail.omega ≤ θ + 2 * ρ - 2 * scaleSlack ∧
      spectralLoss + DITail.omega + (ξ - ρ + scaleSlack) ≤
        (1 - m - scaleSlack) + (θ - scaleSlack) ∧
      ρ + max 0 (θ + ξ - m) + scaleSlack ≤ θ + 2 * ρ - 2 * scaleSlack := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hm0, hρ0, hρ1⟩
  have hmax : ρ + max 0 (θ + ξ - m) + scaleSlack ≤ θ + 2 * ρ - 2 * scaleSlack := by
    rcases le_total 0 (θ + ξ - m) with hp | hn
    · rw [max_eq_right hp]
      dsimp [σ, δ, τ, b, scaleSlack, Payment.dyadicSlack] at *
      linarith
    · rw [max_eq_left hn]
      dsimp [σ, δ, τ, b, scaleSlack, Payment.dyadicSlack] at *
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmax⟩
  all_goals dsimp [σ, δ, τ, b, scaleSlack, Payment.dyadicSlack, spectralLoss, DITail.omega] at *
  all_goals linarith

theorem completionHeight_le_level {x U V C D : ℝ}
    (hx : 0 < x) (hD : 0 < D) (hV : 0 ≤ V)
    (hbase : 20 * x ^ spectralLoss ≤ U * V)
    (hprofile : 20 * x ^ spectralLoss * C ≤ D * U) :
    2 * completionHeight spectralLoss x V C D ≤ U * V := by
  have hp : 0 ≤ 20 * x ^ spectralLoss := by positivity
  have hsecond : 20 * x ^ spectralLoss * (V * C / D) ≤ U * V := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    have hh := mul_le_mul_of_nonneg_right hprofile hV
    convert hh using 1 <;> ring
  unfold completionHeight
  rw [show 2 * (10 * x ^ spectralLoss * max 1 (V * C / D)) =
      (20 * x ^ spectralLoss) * max 1 (V * C / D) by ring,
    mul_max_of_nonneg _ _ hp, mul_one]
  exact max_le hbase hsecond

namespace PhysicalScales

variable {x θ ξ ρ m : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : Payment.TypeIRegion θ ξ ρ m)
    (hm : m ≤ θ + ξ + 1 / 100) (g : PhysicalScales x θ ξ ρ m)

include hx h hm

theorem length_bounds :
    1 ≤ g.V ∧ 1 ≤ g.C ∧ 1 ≤ g.D ∧
      g.U ≤ x ∧ g.V ≤ x ∧ g.C ≤ x ∧ g.D ≤ x ∧ g.U * g.V ≤ x ∧
      x ^ (1 / 10000 : ℝ) ≤ g.C ∧ g.T ≤ g.U * g.V := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  obtain ⟨hVlo, hDlo, hClo, hUhi, hVhi, hChi, hDhi, hUVhi, hUVlo, hprofile, hT⟩ :=
    physical_exponents h hm
  have hCge : x ^ (1 / 10000 : ℝ) ≤ g.C :=
    (Real.rpow_le_rpow_of_exponent_le hx1 hClo).trans g.short_lo
  have hV1 := (Real.one_le_rpow hx1 hVlo).trans g.modulus_lo
  have hC1 := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 10000)).trans hCge
  have hD1 := (Real.one_le_rpow hx1 hDlo).trans g.free_lo
  have hUVlo' : x ^ (θ + 2 * ρ - 2 * scaleSlack) ≤ g.U * g.V := by
    have hh := mul_le_mul g.unit_lo g.modulus_lo (Real.rpow_nonneg hx0.le _)
      (zero_lt_one.trans g.unit_lower).le
    rw [← Real.rpow_add hx0] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hUVhi' : g.U * g.V ≤ x := by
    calc
      _ ≤ x ^ (θ + scaleSlack) * x ^ (2 * ρ + scaleSlack) :=
        mul_le_mul g.unit_hi g.modulus_hi (zero_le_one.trans hV1) (Real.rpow_nonneg hx0.le _)
      _ = x ^ (θ + 2 * ρ + 2 * scaleSlack) := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ x := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hUVhi
  refine ⟨hV1, hC1, hD1, ?_, ?_, ?_, ?_, hUVhi', hCge, ?_⟩
  · exact g.unit_hi.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hUhi)
  · exact g.modulus_hi.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hVhi)
  · exact g.short_hi.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hChi)
  · exact g.free_hi.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hDhi)
  · exact g.determinant_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hT).trans hUVlo')

theorem completed_level : 2 * completionHeight spectralLoss x g.V g.C g.D ≤ g.U * g.V := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  obtain ⟨hV1, hC1, hD1, hUx, hVx, hCx, hDx, hUVx, hClo, hT⟩ := g.length_bounds hx h hm
  obtain ⟨_, _, _, _, _, _, _, _, hUVlo, hprofile, _⟩ := physical_exponents h hm
  have h20 : (20 : ℝ) ≤ x ^ DITail.omega :=
    (by norm_num [DITail.omega] : (20 : ℝ) ≤ 10 ^ (256 : ℕ)).trans
      (fixed_plane_derivative_constant_M26 (Threshold.legacy_quarter_le hx))
  have hbase : 20 * x ^ spectralLoss ≤ g.U * g.V := by
    calc
      _ ≤ x ^ DITail.omega * x ^ spectralLoss := mul_le_mul_of_nonneg_right h20 (by positivity)
      _ = x ^ (spectralLoss + DITail.omega) := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ x ^ (θ + 2 * ρ - 2 * scaleSlack) := Real.rpow_le_rpow_of_exponent_le hx1 hUVlo
      _ = x ^ (θ - scaleSlack) * x ^ (2 * ρ - scaleSlack) := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := mul_le_mul g.unit_lo g.modulus_lo (by positivity) (zero_lt_one.trans g.unit_lower).le
  have hprof : 20 * x ^ spectralLoss * g.C ≤ g.D * g.U := by
    calc
      _ ≤ x ^ DITail.omega * x ^ spectralLoss * x ^ (ξ - ρ + scaleSlack) := by
        gcongr
        exact g.short_hi
      _ = x ^ (spectralLoss + DITail.omega + (ξ - ρ + scaleSlack)) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
      _ ≤ x ^ ((1 - m - scaleSlack) + (θ - scaleSlack)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 hprofile
      _ = x ^ (1 - m - scaleSlack) * x ^ (θ - scaleSlack) := Real.rpow_add hx0 _ _
      _ ≤ _ := mul_le_mul g.free_lo g.unit_lo (by positivity) (zero_le_one.trans hD1)
  exact completionHeight_le_level hx0 (zero_lt_one.trans_le hD1) (zero_le_one.trans hV1) hbase hprof

theorem second_window_level {j : ℕ}
    (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x g.V g.C g.D) + 1)) :
    secondHWindowScale j ≤ g.U * g.V := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have htwo := completionHeight_ge_two (ε := spectralLoss) (V := g.V) (C := g.C) (D := g.D) hx1
    (by norm_num [spectralLoss])
  exact (typeIIShared_second_rounded_scale_le (by linarith only [htwo]) hj).trans (g.completed_level hx h hm)

theorem radial_lower {j : ℕ}
    (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x g.V g.C g.D) + 1)) :
    100 * Real.exp 6 ≤ sourceWindowY g.U g.V g.C (secondHWindowScale j) g.T := by
  obtain ⟨hV1, hC1, hD1, hUx, hVx, hCx, hDx, hUVx, hClo, hT⟩ := g.length_bounds hx h hm
  exact SharedShort.rounded_physical_scale_M0 hx hD1 hClo hV1 (zero_lt_one.trans g.unit_lower)
    (zero_lt_one.trans_le g.determinant_lower) hT hj

theorem radial_upper (j : ℕ) :
    sourceWindowY g.U g.V g.C (secondHWindowScale j) g.T ≤ x ^ (3 : ℕ) := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  obtain ⟨hV1, hC1, hD1, hUx, hVx, hCx, hDx, hUVx, hClo, hT⟩ := g.length_bounds hx h hm
  exact SharedShort.sourceWindowY_upper hx1 (zero_lt_one.trans g.unit_lower).le
    (zero_le_one.trans hV1) (zero_le_one.trans hC1) hUx hVx hCx g.determinant_lower j

theorem level_upper : 4 * (g.U * g.V) ≤ x ^ (3 : ℕ) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hUV := (g.length_bounds hx h hm).2.2.2.2.2.2.2.1
  have h4 : (4 : ℝ) ≤ x ^ (2 : ℕ) :=
    ((by norm_num : (4 : ℝ) ≤ 100000).trans (inner_scale_ge_100000 hx)).trans
      (le_self_pow₀ hx1 (by decide : (2 : ℕ) ≠ 0))
  calc
    _ ≤ 4 * x := mul_le_mul_of_nonneg_left hUV (by norm_num)
    _ ≤ x ^ 2 * x := mul_le_mul_of_nonneg_right h4 hx0.le
    _ = _ := by ring

theorem native_bound (negativeW : Bool) (u : ℕ+) (hu : u ∈ typeISecondWindowPNats g.U)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ζ : ℝ) (R H : Finset ℕ)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) :
    ‖typeISecondSource (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) g.D g.C u (typeISecondWindowPNats g.V)
      (sharedShortSignedWindow negativeW g.T) (typeISecondCompactPNats g.C)
      (fun v w => typeIFirstNativeB f d R₀ H₀ ζ R H F α β A v w)‖ ^ 2 ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
        correctedKSq g.U g.V g.T g.C g.D *
          typeIFirstCoefficientEnergy f d R₀ H₀ ζ
            (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
              typeIFirstRowCarrier R H F α β) A) A := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hx3 : x ≤ x ^ (3 : ℕ) := le_self_pow₀ hx1 (by decide : (3 : ℕ) ≠ 0)
  obtain ⟨hV1, hC1, hD1, hUx, hVx, hCx, hDx, hUVx, hClo, hT⟩ := g.length_bounds hx h hm
  have hTx := hT.trans hUVx
  exact nativeFirstSource_classical_bound_M0 hx g.unit_lower hV1 g.determinant_lower hT
    hD1 (hDx.trans hx3) hC1 (hCx.trans hx3) (hUx.trans hx3) (hVx.trans hx3) (hTx.trans hx3)
    (g.level_upper hx h hm) negativeW u hu f d R₀ H₀ ζ R H F α β A
    (fun j hj => g.second_window_level hx h hm hj)
    (fun j hj => g.radial_lower hx h hm hj) (fun j _ => g.radial_upper hx h hm j)

end PhysicalScales
end
end Erdos287.ClassicalDI.TypeI
