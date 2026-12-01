import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.PhysicalData
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.RootModulus
import Erdos287.ClassicalDI.SharedShort.Deletion.ActualRegion

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment AffineDivisorMean
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem constant512_le_one_thousandth_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (512 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := by
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (Dispersion.hundred_le_omega_power hN) 2
  rw [← Real.rpow_mul_natCast (Threshold.pos_of_quarter_le hN).le] at hp
  exact ((by norm_num : (512 : ℝ) ≤ 100 ^ (2 : ℕ)).trans hp).trans
    (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by norm_num))

structure DeletionGeometry {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (a b c : ℕ) : Prop where
  short_eight : 8 ≤ (2 : ℝ) ^ c
  short_long : (2 : ℝ) ^ b ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (a + 2)
  short_lcm : (2 : ℝ) ^ b ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ lcmDyadicIndex N
  short_order : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ b
  separation : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ b / (2 : ℝ) ^ c
  product_long : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (a + 2)) * (2 : ℝ) ^ (b + 1) ≤ N ^ (2 : ℕ)
  product_lcm : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ lcmDyadicIndex N) * (2 : ℝ) ^ (b + 1) ≤ N ^ (2 : ℕ)
  slope_short : A.primeSlopes (e (.inl 1)) ≤ 2 ^ b
  short_lower : N ^ (2 * δ) ≤ (2 : ℝ) ^ b
  cross_long : 64 * (2 : ℝ) ^ c * (2 : ℝ) ^ b ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (a + 2)
  cross_lcm : 64 * (2 : ℝ) ^ c * (2 : ℝ) ^ b ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ lcmDyadicIndex N

theorem deletionGeometry_of_cellLengths {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v)) {Y HU j a b c : ℕ}
    {box : Fin (HeathBrown.factors HU j).length → ℕ}
    {selection : Finset (Fin (HeathBrown.factors HU j).length)}
    (g : CellLengths N x Y HU j a b box selection)
    (hS8 : 8 ≤ (2 : ℝ) ^ c)
    (hSV : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ b)
    (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ b / (2 : ℝ) ^ c) :
    DeletionGeometry A e N a b c := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  let Aj : ℝ := A.primeSlopes (e (.inl 1))
  have hAj1 : 1 ≤ Aj := by
    dsimp only [Aj]
    exact_mod_cast A.primeSlopes_pos (e (.inl 1))
  have hAj : Aj ≤ N ^ IntervalMean.v := by
    have hW : (1 : ℝ) ≤ SieveModel.modulus A := by exact_mod_cast SieveModel.modulus_pos A
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ Aj) hW).trans
      (Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 1)))
  have hconst := constant512_le_one_thousandth_M0 hN
  have hsmall (z : ℝ) (hz : z ≤ 100) : z ≤ N ^ IntervalMean.v :=
    hz.trans (Dispersion.hundred_le_omega_power hN)
  have hV2 : ((2 : ℝ) ^ b) ^ 2 ≤ N ^ (3 / 5 : ℝ) := by
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ b) g.short_power_upper 2).trans_eq
    rw [← Real.rpow_mul_natCast hN0.le]
    norm_num
  have h160 : 160 * N ^ (3 / 5 : ℝ) ≤ N ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (3 / 5 : ℝ) := by gcongr; linarith only [hconst]
      _ = N ^ ((1 / 1000 : ℝ) + 3 / 5) := (Real.rpow_add hN0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h64M : 64 * ((2 : ℝ) ^ b) ^ 2 ≤ 4 * (2 : ℝ) ^ a := by
    nlinarith only [hV2, h160, g.long_lower]
  have hSVcross : 64 * (2 : ℝ) ^ c * (2 : ℝ) ^ b ≤ 64 * ((2 : ℝ) ^ b) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hSV (show 0 ≤ (2 : ℝ) ^ b by positivity)]
  have hcrossM : 64 * (2 : ℝ) ^ c * (2 : ℝ) ^ b ≤ Aj * (4 * (2 : ℝ) ^ a) :=
    hSVcross.trans (h64M.trans (le_mul_of_one_le_left (by positivity) hAj1))
  have h64D : 64 * N ^ (3 / 5 : ℝ) ≤ N ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (3 / 5 : ℝ) := by gcongr; linarith only [hconst]
      _ = N ^ ((1 / 1000 : ℝ) + 3 / 5) := (Real.rpow_add hN0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hDscale := lcmDyadicIndex_bounds_M0 hN
  have hDu := hDscale.2
  have hVupper := g.short_power_upper
  have hDlong : N ^ (3 / 2 : ℝ) ≤ Aj * (2 : ℝ) ^ lcmDyadicIndex N :=
    hDscale.1.trans (le_mul_of_one_le_left (by positivity) hAj1)
  have hcrossD : 64 * (2 : ℝ) ^ c * (2 : ℝ) ^ b ≤ Aj * (2 : ℝ) ^ lcmDyadicIndex N :=
    hSVcross.trans ((mul_le_mul_of_nonneg_left hV2 (by norm_num)).trans (h64D.trans hDlong))
  have hprodM : 16 * Aj * ((2 : ℝ) ^ a * (2 : ℝ) ^ b) ≤ N ^ (2 : ℕ) := by
    calc
      _ ≤ N ^ IntervalMean.v * N ^ IntervalMean.v * N ^ (1 + 2 * IntervalMean.v) := by
        gcongr
        · exact hsmall 16 (by norm_num)
        · exact g.product_upper.trans hxN
      _ = N ^ (1 + 4 * IntervalMean.v) := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast N 2]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [IntervalMean.v])
  have hprodD : 4 * Aj * (2 : ℝ) ^ lcmDyadicIndex N * (2 : ℝ) ^ b ≤ N ^ (2 : ℕ) := by
    calc
      _ ≤ 4 * N ^ IntervalMean.v * (4 * N ^ (3 / 2 : ℝ)) * N ^ (3 / 10 : ℝ) := by gcongr
      _ = 16 * (N ^ IntervalMean.v * N ^ (3 / 2 : ℝ) * N ^ (3 / 10 : ℝ)) := by ring
      _ ≤ N ^ IntervalMean.v * (N ^ IntervalMean.v * N ^ (3 / 2 : ℝ) * N ^ (3 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hsmall 16 (by norm_num)) (by positivity)
      _ = N ^ (2 * IntervalMean.v + 9 / 5) := by
        rw [mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast N 2]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [IntervalMean.v])
  have hfour : (2 : ℝ) ^ (a + 2) = 4 * (2 : ℝ) ^ a := by rw [pow_add]; norm_num; ring
  refine {
    short_eight := hS8
    short_long := ?_
    short_lcm := ?_
    short_order := hSV
    separation := hsep
    product_long := ?_
    product_lcm := ?_
    slope_short := ?_
    short_lower := ?_
    cross_long := ?_
    cross_lcm := hcrossD }
  · rw [hfour]
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ (2 : ℝ) ^ b)
      (by linarith only [hS8] : 1 ≤ 64 * (2 : ℝ) ^ c)).trans hcrossM
  · exact (g.short_power_upper.trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (3 / 10 : ℝ) ≤ 3 / 2))).trans hDlong
  · rw [hfour, pow_succ]
    convert hprodM using 1 <;> ring
  · rw [pow_succ]
    convert hprodD using 1 <;> ring
  · have hh := hAj.trans ((Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num [IntervalMean.v] : IntervalMean.v ≤ 3 / 40)).trans g.short_power_lower)
    dsimp only [Aj] at hh
    exact_mod_cast hh
  · exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ] : 2 * δ ≤ 3 / 40)).trans g.short_power_lower
  · rw [hfour]
    exact hcrossM

end
end Erdos287.ClassicalDI.SharedShort.HB
