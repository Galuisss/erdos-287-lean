import Erdos287.ClassicalDI.Dispersion.GammaGeometry
import Erdos287.ClassicalDI.Threshold.BoxBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem typeII_eighty_le_common_inner {v : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) :
    Real.exp (-(v ^ (1 / 16 : ℝ)) / 80) ≤ Real.exp (-(v ^ (1 / 30 : ℝ)) / 4) := by
  have hr := Threshold.separated_power_ratio hv (a := 1 / 16) (b := 1 / 30) (e := 5)
    (by norm_num) (by norm_num)
  norm_num at hr
  apply Real.exp_le_exp.mpr
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 2 ^ 1000).trans hv
  linarith [Real.rpow_nonneg hv0 (1 / 30 : ℝ)]

theorem primeDyadicUpper_fixed_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L R t block : ℕ}
    (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (hb : block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t)) :
    (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ 100 * A.modulus * N := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  obtain ⟨m, hm, hi⟩ := mem_image.mp hb
  have hm0 : 0 < m := by have := (mem_Ioc.mp hm).1; omega
  have hms : m ∈ dyadicSlice (Ioc (A.primeForm (e (.inl 0)) L) t) block := mem_filter.mpr ⟨hm, hi⟩
  have hpow := (dyadicSlice_positive_bounds _ hms hm0).1
  have hxm : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ 2 * (m : ℝ) := by
    unfold Erdos287.FactorableUpper.dyadicUpper
    rw [pow_succ]
    exact_mod_cast (by nlinarith only [hpow] : 2 ^ block * 2 ≤ 2 * m)
  have hmR : (m : ℝ) ≤ A.primeForm (e (.inl 0)) R := by exact_mod_cast (mem_Ioc.mp hm).2.trans htt
  have hiD : (A.primeSlopes (e (.inl 0)) : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus (e (.inl 0)))
  have hform : (A.primeForm (e (.inl 0)) R : ℝ) ≤ (A.modulus : ℝ) * (40 * N) + 1 := by
    change ((A.modulus / A.point (e (.inl 0)) * R + 1 : ℕ) : ℝ) ≤ _
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hh := mul_le_mul hiD hRN (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ A.modulus)
    exact add_le_add (by simpa only [IntegerTemplate.primeSlopes] using hh) le_rfl
  have hDN : (1 : ℝ) ≤ (A.modulus : ℝ) * N := one_le_mul_of_one_le_of_one_le hD1 hN1
  exact (hxm.trans (mul_le_mul_of_nonneg_left (hmR.trans hform) (by norm_num))).trans (by nlinarith only [hDN])

theorem rpow_le_tiny_linear {v a : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) (ha : a ≤ 1 / 2) :
    v ^ a ≤ (typeISmoothingExponent / 8) * v := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < 2 ^ 1000).trans_le hv
  have hv1 : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  have hbig : (10 : ℝ) ^ 16 ≤ v ^ (1 / 2 : ℝ) :=
    (by norm_num : (10 : ℝ) ^ 16 ≤ 2 ^ 54).trans
      (Threshold.dyadic_rpow_lower (by norm_num) hv (e := 54) (by norm_num))
  have hm := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hv0.le (1 / 2 : ℝ))
  rw [← Real.rpow_add hv0] at hm
  norm_num at hm
  have hp := Real.rpow_le_rpow_of_exponent_le hv1 ha
  norm_num [typeISmoothingExponent]
  linarith only [hm, hp, hbig]

theorem smoothing_power_le_inner_error {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    N ^ (1 - typeISmoothingExponent / 8) ≤
      N * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 80) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hp := rpow_le_tiny_linear (Threshold.log_ge_two_pow_thousand hN) (a := 1 / 16) (by norm_num)
  have hpos : 0 ≤ (Real.log N) ^ (1 / 16 : ℝ) :=
    Real.rpow_nonneg (by have := Threshold.one_le_log_of_quarter_le hN; linarith) _
  have he : -(typeISmoothingExponent / 8) * Real.log N ≤ -((Real.log N) ^ (1 / 16 : ℝ)) / 80 := by
    linarith only [hp, hpos]
  calc
    _ = N * Real.exp (-(typeISmoothingExponent / 8) * Real.log N) := by
      rw [Real.rpow_def_of_pos hN0,
        show Real.log N * (1 - typeISmoothingExponent / 8) =
          Real.log N + (-(typeISmoothingExponent / 8) * Real.log N) by ring,
        Real.exp_add, Real.exp_log hN0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hN0.le

theorem actual_box_errors_le_common_inner {N x D : ℝ} (P : Prop) [Decidable P]
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hD : 1 ≤ D) (hxD : x ≤ 100 * D * N) :
    (if P then x ^ (1 - τ / 4) else x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 80)) +
        N ^ (1 - typeISmoothingExponent / 8) ≤
      (200 * D * N) * Real.exp (-((Real.log N) ^ (1 / 30 : ℝ)) / 4) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hlog := Real.log_le_log hN0 hNx
  have hTI := Threshold.typeI_power_to_inner_error (Threshold.log_ge_two_pow_thousand hN)
  have hII := typeII_eighty_le_common_inner (Threshold.log_ge_two_pow_thousand hN)
  have hmain : (if P then x ^ (1 - τ / 4) else x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 80)) ≤
      (100 * D * N) * Real.exp (-((Real.log N) ^ (1 / 30 : ℝ)) / 4) := by
    split_ifs
    · have he : -τ * Real.log x / 4 ≤ -τ * Real.log N / 4 := by norm_num [τ]; linarith only [hlog]
      calc
        _ = x * Real.exp (-τ * Real.log x / 4) := by
          rw [Real.rpow_def_of_pos hx0,
            show Real.log x * (1 - τ / 4) = Real.log x + (-τ * Real.log x / 4) by ring,
            Real.exp_add, Real.exp_log hx0]
        _ ≤ x * Real.exp (-τ * Real.log N / 4) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hx0.le
        _ ≤ x * Real.exp (-((Real.log N) ^ (1 / 30 : ℝ)) / 4) := mul_le_mul_of_nonneg_left hTI hx0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hxD (Real.exp_nonneg _)
    · have hr := Real.rpow_le_rpow (zero_le_one.trans hv) hlog (by norm_num : (0 : ℝ) ≤ 1 / 16)
      have he : -((Real.log x) ^ (1 / 16 : ℝ)) / 80 ≤ -((Real.log N) ^ (1 / 16 : ℝ)) / 80 := by linarith only [hr]
      exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr he).trans hII) hx0.le).trans
        (mul_le_mul_of_nonneg_right hxD (Real.exp_nonneg _))
  have hsmall : N ^ (1 - typeISmoothingExponent / 8) ≤
      (100 * D * N) * Real.exp (-((Real.log N) ^ (1 / 30 : ℝ)) / 4) := by
    apply (smoothing_power_le_inner_error hN).trans
    apply mul_le_mul (by nlinarith only [hD, hN0] : N ≤ 100 * D * N) hII (Real.exp_nonneg _) (by positivity)
  exact (add_le_add hmain hsmall).trans_eq (by ring)

end
end Erdos287.ClassicalDI.Dispersion
