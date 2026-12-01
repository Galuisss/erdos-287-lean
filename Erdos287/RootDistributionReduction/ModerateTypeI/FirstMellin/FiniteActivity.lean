module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

 theorem typeIFirst_scaled_box_activity {x ξ : ℝ} (d r c R C : ℕ)
    (hr : R ≤ r ∧ r ≤ 2 * R) (hc : C ≤ c ∧ c ≤ 2 * C)
    (hq : x ^ ξ ≤ (((d * r) * (d * c) : ℕ) : ℝ) ∧
      (((d * r) * (d * c) : ℕ) : ℝ) ≤ 2 * x ^ ξ) :
    x ^ ξ ≤ 4 * (d : ℝ) ^ 2 * R * C ∧ (d : ℝ) ^ 2 * R * C ≤ 2 * x ^ ξ := by
  have hr' : (R : ℝ) ≤ r ∧ (r : ℝ) ≤ 2 * R := by exact_mod_cast hr
  have hc' : (C : ℝ) ≤ c ∧ (c : ℝ) ≤ 2 * C := by exact_mod_cast hc
  have hl : (R : ℝ) * C ≤ (r : ℝ) * c :=
    mul_le_mul hr'.1 hc'.1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu : (r : ℝ) * c ≤ (2 * R) * (2 * C) :=
    mul_le_mul hr'.2 hc'.2 (Nat.cast_nonneg _) (by positivity)
  have hq' : x ^ ξ ≤ (d : ℝ) ^ 2 * r * c ∧ (d : ℝ) ^ 2 * r * c ≤ 2 * x ^ ξ := by
    simpa only [Nat.cast_mul, show (d : ℝ) * r * ((d : ℝ) * c) = (d : ℝ) ^ 2 * r * c by ring] using hq
  have hl' := mul_le_mul_of_nonneg_left hl (sq_nonneg (d : ℝ))
  have hu' := mul_le_mul_of_nonneg_left hu (sq_nonneg (d : ℝ))
  constructor <;> nlinarith only [hl', hu', hq'.1, hq'.2]

 theorem typeIFirst_scaled_dyadic_floor_cap {U : ℝ} (hU : 0 ≤ U) (d b : ℕ) (hd : 0 < d)
    (hex : ∃ r : ℕ, 0 < r ∧ r ≤ ⌊U⌋₊ / d ∧ Nat.log 2 r = b) :
    (d : ℝ) * (2 : ℝ) ^ b ≤ U := by
  obtain ⟨r, hr, hru, hb⟩ := hex
  have hl : 2 ^ b ≤ r := by rw [← hb]; exact Nat.pow_log_le_self 2 hr.ne'
  have hu : d * r ≤ ⌊U⌋₊ := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hru
  have hnat : d * 2 ^ b ≤ ⌊U⌋₊ := (Nat.mul_le_mul_left d hl).trans hu
  have hreal : (d : ℝ) * (2 : ℝ) ^ b ≤ (⌊U⌋₊ : ℝ) := by exact_mod_cast hnat
  exact hreal.trans (Nat.floor_le hU)

 theorem typeIFirst_short_dyadic_activity {x M D n : ℝ} (hM : 0 < M)
    (hn : x / (4 * M) < n ∧ n < 2 * x / M) (hbox : D ≤ n ∧ n ≤ 2 * D) :
    x / (8 * M) < D ∧ D < 2 * x / M := by
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < 8 * M)).mpr
    have hh := (div_lt_iff₀ (by positivity : 0 < 4 * M)).mp (hn.1.trans_le hbox.2)
    nlinarith only [hh]
  · exact hbox.1.trans_lt hn.2

 theorem typeIFirst_modulus_le_long_scale {x F d R S : ℝ} (hx : 1 < x)
    (h4 : 4 ≤ x ^ (1 / 100 : ℝ)) (hF : F ≤ x ^ (1 / 100 : ℝ))
    (hd : 0 ≤ d) (hdu : d ≤ x ^ (1 / 100 : ℝ)) (hR : 0 ≤ R)
    (hS : 0 ≤ S) (hSu : S ≤ x ^ (31 / 100 : ℝ))
    (hmain : x ^ (49 / 100 : ℝ) ≤ 4 * d * R * S) : F ≤ R := by
  by_contra hh
  have hRu : R ≤ x ^ (1 / 100 : ℝ) := (lt_of_not_ge hh).le.trans hF
  have hp : 4 * d * R * S ≤ x ^ (34 / 100 : ℝ) := by
    calc
      _ ≤ x ^ (1 / 100 : ℝ) * x ^ (1 / 100 : ℝ) * x ^ (1 / 100 : ℝ) * x ^ (31 / 100 : ℝ) := by
        gcongr
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans hx), ← Real.rpow_add (zero_lt_one.trans hx),
          ← Real.rpow_add (zero_lt_one.trans hx)]
        congr 1
        norm_num
  exact (not_le_of_gt (Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num : (34 / 100 : ℝ) < 49 / 100)))
    (hmain.trans hp)

end Erdos287.PairPrimeMoment
