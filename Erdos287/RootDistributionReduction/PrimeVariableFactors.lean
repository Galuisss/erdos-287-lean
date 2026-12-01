import Erdos287.RootDistributionReduction.FixedRootDomain

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

def primeVariableIntercept {k : ℕ} (A : IntegerTemplate k) (i l : Fin k) : ℤ :=
  (A.primeSlopes i : ℤ) - A.primeSlopes l

def primeVariableValue {k : ℕ} (A : IntegerTemplate k) (i l : Fin k) (m : ℕ) : ℤ :=
  (A.primeSlopes l : ℤ) * m + primeVariableIntercept A i l

theorem primeVariableValue_affine {k : ℕ} (A : IntegerTemplate k) (i l : Fin k) (r : ℕ) :
    primeVariableValue A i l (A.primeForm i r) = (A.primeSlopes i : ℤ) * A.primeForm l r := by
  simp only [primeVariableValue, primeVariableIntercept, IntegerTemplate.primeForm,
    IntegerTemplate.primeSlopes, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring

theorem primeVariableValue_pos {k : ℕ} (A : IntegerTemplate k) (i l : Fin k) {m : ℕ} (hm : 1 ≤ m) :
    0 < primeVariableValue A i l m := by
  have hi : (0 : ℤ) < A.primeSlopes i := by exact_mod_cast A.primeSlopes_pos i
  have hl : (0 : ℤ) < A.primeSlopes l := by exact_mod_cast A.primeSlopes_pos l
  have hmZ : (1 : ℤ) ≤ m := by exact_mod_cast hm
  unfold primeVariableValue primeVariableIntercept
  nlinarith

theorem primeVariableValue_natAbs_le {k : ℕ} (A : IntegerTemplate k) (i l : Fin k) {m : ℕ} (hm : 1 ≤ m) :
    (primeVariableValue A i l m).natAbs ≤ A.modulus * (m + 1) := by
  have hi : A.primeSlopes i ≤ A.modulus := Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hl : A.primeSlopes l ≤ A.modulus := Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus l)
  have hv := (primeVariableValue_pos A i l hm).le
  have hiZ : (A.primeSlopes i : ℤ) ≤ A.modulus := by exact_mod_cast hi
  have hlZ : (A.primeSlopes l : ℤ) ≤ A.modulus := by exact_mod_cast hl
  have hb : primeVariableValue A i l m ≤ (A.modulus : ℤ) * ((m : ℤ) + 1) := by
    unfold primeVariableValue primeVariableIntercept
    have hh := mul_le_mul_of_nonneg_right hlZ (by positivity : (0 : ℤ) ≤ m)
    nlinarith only [hh, hiZ, show (0 : ℤ) ≤ A.primeSlopes l by positivity]
  have he : ((primeVariableValue A i l m).natAbs : ℤ) = primeVariableValue A i l m := by
    rw [Int.natCast_natAbs, abs_of_nonneg hv]
  exact_mod_cast (he.symm ▸ hb)

theorem merged_coordinate_dvd_primeModulus {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (i j l : Fin k) (d f : Fin k → ℕ) (q : ℕ) :
    Nat.lcm (addSiftingDivisor d j q l) (f l) ∣ primeModulus A U i (addSiftingDivisor d j q) f := by
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun a ↦ Nat.lcm (addSiftingDivisor d j q a) (f a)) (Finset.mem_univ l)) _) _

/-- The full CRT product class forces each literal affine factor used in the
Type II divisor-control weight. -/
theorem root_product_divides_primeVariableValue {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (i j l : Fin k) (d f : Fin k → ℕ) (q m : ℕ) (hc : rootCRTCompatible A U j d f q)
    (hprod : m ≡ A.primeForm i (rootCRTResidue A U j d f q)
      [MOD primeModulus A U i (addSiftingDivisor d j q) f]) :
    (Nat.lcm (addSiftingDivisor d j q l) (f l) : ℤ) ∣ primeVariableValue A i l m := by
  let c := Nat.lcm (addSiftingDivisor d j q l) (f l)
  let r := rootCRTResidue A U j d f q
  have hroot := (rootCRTResidue_spec A U j d f q hc r).mpr (Nat.ModEq.refl r)
  have hz : (A.primeForm l r : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hroot.2 l)
  have hmod := hprod.of_dvd (merged_coordinate_dvd_primeModulus A U i j l d f q)
  have heq : (m : ZMod c) = (A.primeForm i r : ZMod c) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hval : (primeVariableValue A i l m : ZMod c) = 0 := by
    calc
      _ = (primeVariableValue A i l (A.primeForm i r) : ZMod c) := by
        simp only [primeVariableValue, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        rw [heq]
      _ = 0 := by
        rw [primeVariableValue_affine]
        simp only [Int.cast_mul, Int.cast_natCast, hz, mul_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hval

theorem root_original_labels_divide_primeVariableValue {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (i j l : Fin k) (d f : Fin k → ℕ) (q m : ℕ) (hc : rootCRTCompatible A U j d f q)
    (hprod : m ≡ A.primeForm i (rootCRTResidue A U j d f q)
      [MOD primeModulus A U i (addSiftingDivisor d j q) f]) :
    (d l : ℤ) ∣ primeVariableValue A i l m ∧ (f l : ℤ) ∣ primeVariableValue A i l m := by
  have hv := root_product_divides_primeVariableValue A U i j l d f q m hc hprod
  have hd : d l ∣ Nat.lcm (addSiftingDivisor d j q l) (f l) :=
    (addSiftingDivisor_coordinate_dvd d j q l).trans (Nat.dvd_lcm_left _ _)
  have hf : f l ∣ Nat.lcm (addSiftingDivisor d j q l) (f l) := Nat.dvd_lcm_right _ _
  exact ⟨(by exact_mod_cast hd : (d l : ℤ) ∣ (Nat.lcm (addSiftingDivisor d j q l) (f l) : ℤ)).trans hv,
    (by exact_mod_cast hf : (f l : ℤ) ∣ (Nat.lcm (addSiftingDivisor d j q l) (f l) : ℤ)).trans hv⟩

attribute [local irreducible] sieveDimension M26

/-- The literal B5 affine factors fit the existing cubic value budget on the
whole positive product box m≤N². -/
theorem primeVariableValue_cube_bound_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i l : Fin sieveDimension)
    {m : ℕ} (hm : 1 ≤ m) (hmN : (m : ℝ) ≤ N ^ (2 : ℕ)) :
    ((primeVariableValue A i l m).natAbs : ℝ) ≤ N ^ (3 : ℕ) := by
  let C := N ^ (1 / 1000 : ℝ)
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hC0 : 0 ≤ C := Real.rpow_nonneg hN0.le _
  have hC2 : 2 ≤ C := (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by exact_mod_cast preSieveModulus_pos _ _
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hDsmall : (A.modulus : ℝ) ≤ C := by
    apply le_trans _ (fixed_scale_M26 A hD hN)
    calc
      _ = 1 * (A.modulus : ℝ) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> first | exact hW1 | exact hk1 | norm_num
  have hNsq : (1 : ℝ) ≤ N ^ (2 : ℕ) := one_le_pow₀ hN1
  calc
    _ ≤ (A.modulus : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast primeVariableValue_natAbs_le A i l hm
    _ ≤ C * (2 * N ^ (2 : ℕ)) := mul_le_mul hDsmall (by linarith only [hmN, hNsq]) (by positivity) hC0
    _ ≤ C * (C * N ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC2 (by positivity)) hC0
    _ = N ^ ((1 / 1000 : ℝ) + 1 / 1000 + 2) := by
      dsimp [C]
      rw [← mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_natCast N 2, ← Real.rpow_add hN0]
      norm_num
    _ ≤ N ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = _ := Real.rpow_natCast N 3

end

end Erdos287.PairPrimeMoment
