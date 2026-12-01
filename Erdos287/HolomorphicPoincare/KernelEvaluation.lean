module

public import Erdos287.HolomorphicPoincare.BesselIntegral
public import Erdos287.HolomorphicPoincare.GeometricExpansion

/-! Exact native J-Bessel evaluation of the actual holomorphic Bruhat-cell kernel. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare
open scoped MatrixGroups

lemma scaledInversion_coe (c : ℝ) (hc : c ≠ 0) (z : UpperHalfPlane) :
    ((scaledInversion c hc • z : UpperHalfPlane) : ℂ) = -1 / ((c : ℂ) ^ 2 * z) := by
  rw [coe_specialLinearGroup_apply]
  simp [scaledInversion]
  field_simp

lemma geometricKernel_eq_exponential (w n : ℕ) (m : ℤ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    geometricKernel w n m c hc hy t = (c : ℂ) ^ (-((2 * w : ℕ) : ℤ)) *
      (Complex.exp (((-2 * Real.pi * Complex.I * n) / (c : ℂ) ^ 2) /
        (horocyclePoint t y hy : ℂ)) *
        (horocyclePoint t y hy : ℂ) ^ (-((2 * w : ℕ) : ℤ)) *
          Complex.exp ((-2 * Real.pi * t * (m : ℝ) : ℝ) * Complex.I)) := by
  have hs : seed n (scaledInversion c hc • horocyclePoint t y hy) =
      Complex.exp (((-2 * Real.pi * Complex.I * n) / (c : ℂ) ^ 2) /
        (horocyclePoint t y hy : ℂ)) := by
    unfold seed
    rw [scaledInversion_coe]
    congr 1
    ring
  have hp : phase (-m) t = Complex.exp ((-2 * Real.pi * t * (m : ℝ) : ℝ) * Complex.I) := by
    unfold phase
    congr 1
    push_cast
    ring
  simp only [geometricKernel, hs, hp, mul_zpow]
  ring

lemma holomorphic_bessel_prefactor {k : ℕ} (hk : 1 ≤ k) {c R m : ℝ}
    (hc : c ≠ 0) (hR : R ≠ 0) :
    (c : ℂ) ^ (-(k : ℤ)) *
      (((-2 * Real.pi * Complex.I) ^ k * (m : ℂ) ^ (k - 1)) /
        ((2 * Real.pi * R / c : ℝ) : ℂ) ^ (k - 1)) =
      ((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ k *
        ((m / R : ℝ) : ℂ) ^ (k - 1) := by
  have hbase : -2 * Real.pi * Complex.I = (-Complex.I) * (2 * Real.pi : ℂ) := by ring
  have hp : (2 * Real.pi : ℂ) ^ k =
      (2 * Real.pi : ℂ) ^ (k - 1) * (2 * Real.pi : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hcp : (c : ℂ) ^ k = (c : ℂ) ^ (k - 1) * c := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [zpow_neg, zpow_natCast, hbase, mul_pow]
  push_cast
  rw [mul_pow] at hp
  rw [div_pow, mul_pow, hp, hcp]
  field_simp
  rw [← mul_pow, ← mul_pow]
  congr 1
  field_simp

/-- The real Poincaré Bruhat-cell integral has the exact classical J-kernel at every even weight
at least two. -/
theorem integral_geometricKernel_besselJ {w n : ℕ} (hw : 1 ≤ w) (hn : 0 < n)
    {m : ℤ} (hm : 0 < m) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (∫ t : ℝ, geometricKernel w n m c hc.ne' hy t) =
      (((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ (2 * w) *
        (((m : ℝ) / Real.sqrt ((n : ℝ) * m) : ℝ) : ℂ) ^ (2 * w - 1)) *
          (Real.exp (-2 * Real.pi * m * y) : ℂ) *
            Complex.besselJ (2 * w - 1 : ℕ)
              ((4 * Real.pi * Real.sqrt ((n : ℝ) * m) / c : ℝ) : ℂ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hroot : Real.sqrt ((n : ℝ) * m) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hnR hmR)).ne'
  have hweight : 2 * w - 2 + 2 = 2 * w := by omega
  have horder : 2 * w - 2 + 1 = 2 * w - 1 := by omega
  simp_rw [geometricKernel_eq_exponential]
  rw [integral_const_mul]
  have hh := integral_exponential_reciprocal_besselJ (2 * w - 2) hnR hmR hc hy
  rw [hweight, horder] at hh
  simp only [Complex.ofReal_natCast] at hh
  rw [hh]
  have he : Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * (m : ℝ)) =
      (Real.exp (-2 * Real.pi * m * y) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have harg : 2 * ((2 * Real.pi * Real.sqrt ((n : ℝ) * m) / c : ℝ) : ℂ) =
      ((4 * Real.pi * Real.sqrt ((n : ℝ) * m) / c : ℝ) : ℂ) := by push_cast; ring
  rw [he, harg]
  rw [← mul_assoc, ← mul_assoc,
    holomorphic_bessel_prefactor (by omega : 1 ≤ 2 * w) hc.ne' hroot]

end

end Erdos287.HolomorphicPoincare
