import Erdos287.ClassicalDI.TypeI.Geometry

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

structure FixedScales (x θ ξ ρ m : ℝ) where
  U : ℝ
  C : ℝ
  D : ℝ
  R : ℝ
  Wcap : ℝ
  unit_lower : 1 < U
  unit_lo : x ^ (θ - scaleSlack) ≤ U
  unit_hi : U ≤ x ^ (θ + scaleSlack)
  short_lo : x ^ (ξ - ρ - scaleSlack) ≤ C
  short_hi : C ≤ x ^ (ξ - ρ + scaleSlack)
  free_lo : x ^ (1 - m - scaleSlack) ≤ D
  free_hi : D ≤ x ^ (1 - m + scaleSlack)
  long_lo : x ^ (ρ - scaleSlack / 4) ≤ R
  long_hi : R ≤ x ^ (ρ + scaleSlack / 4)
  determinant_cap : Wcap ≤ x ^ (ρ + max 0 (θ + ξ - m) + scaleSlack / 2)

theorem four_le_halfSlack_power {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    (4 : ℝ) ≤ x ^ (scaleSlack / 2) := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  apply ((by norm_num : (4 : ℝ) ≤ 10 ^ (256 : ℕ)).trans
    (fixed_plane_derivative_constant_M26 (Threshold.legacy_quarter_le hx))).trans
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [DITail.omega, scaleSlack, Payment.dyadicSlack])

def FixedScales.shell {x θ ξ ρ m : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (g : FixedScales x θ ξ ρ m) (V T : ℝ)
    (hVlo : g.R ^ 2 / 2 ≤ V) (hVhi : V ≤ 4 * g.R ^ 2)
    (hTlo : 1 ≤ T) (hThi : T ≤ 2 * g.Wcap) : PhysicalScales x θ ξ ρ m := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have h4 := four_le_halfSlack_power hx
  have h2 : (2 : ℝ) ≤ x ^ (scaleSlack / 2) := (by norm_num : (2 : ℝ) ≤ 4).trans h4
  have hR0 : 0 ≤ g.R := (Real.rpow_nonneg hx0.le _).trans g.long_lo
  have hRl : x ^ (2 * ρ - scaleSlack / 2) ≤ g.R ^ 2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) g.long_lo 2
    rw [← Real.rpow_mul_natCast hx0.le] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hRh : g.R ^ 2 ≤ x ^ (2 * ρ + scaleSlack / 2) := by
    have hh := pow_le_pow_left₀ hR0 g.long_hi 2
    rw [← Real.rpow_mul_natCast hx0.le] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hVl : x ^ (2 * ρ - scaleSlack) ≤ V := by
    apply le_trans _ hVlo
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ x ^ (2 * ρ - scaleSlack) * x ^ (scaleSlack / 2) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
      _ = x ^ (2 * ρ - scaleSlack / 2) := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := hRl
  have hVh : V ≤ x ^ (2 * ρ + scaleSlack) := by
    calc
      _ ≤ 4 * g.R ^ 2 := hVhi
      _ ≤ x ^ (scaleSlack / 2) * x ^ (2 * ρ + scaleSlack / 2) :=
        mul_le_mul h4 hRh (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  have hTh : T ≤ x ^ (ρ + max 0 (θ + ξ - m) + scaleSlack) := by
    calc
      _ ≤ 2 * g.Wcap := hThi
      _ ≤ 2 * x ^ (ρ + max 0 (θ + ξ - m) + scaleSlack / 2) :=
        mul_le_mul_of_nonneg_left g.determinant_cap (by norm_num)
      _ ≤ x ^ (scaleSlack / 2) * x ^ (ρ + max 0 (θ + ξ - m) + scaleSlack / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  exact {
    U := g.U
    V := V
    C := g.C
    D := g.D
    T := T
    unit_lower := g.unit_lower
    determinant_lower := hTlo
    unit_lo := g.unit_lo
    unit_hi := g.unit_hi
    modulus_lo := hVl
    modulus_hi := hVh
    short_lo := g.short_lo
    short_hi := g.short_hi
    free_lo := g.free_lo
    free_hi := g.free_hi
    determinant_hi := hTh }

end
end Erdos287.ClassicalDI.TypeI
