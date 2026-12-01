import Erdos287.RootDistributionReduction.FactoredRootDomain

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

def scaledPrimeVariableIntercept {k : ℕ} (A : IntegerTemplate k) (i j l : Fin k) : ℤ :=
  (A.primeSlopes j : ℤ) * primeVariableIntercept A i l

def scaledPrimeVariableValue {k : ℕ} (A : IntegerTemplate k) (i j l : Fin k) (M : ℕ) : ℤ :=
  (A.primeSlopes l : ℤ) * M + scaledPrimeVariableIntercept A i j l

theorem scaledPrimeVariableValue_mul {k : ℕ} (A : IntegerTemplate k) (i j l : Fin k) (m : ℕ) :
    scaledPrimeVariableValue A i j l (A.primeSlopes j * m) =
      (A.primeSlopes j : ℤ) * primeVariableValue A i l m := by
  simp only [scaledPrimeVariableValue, scaledPrimeVariableIntercept, primeVariableValue, Nat.cast_mul]
  ring

theorem scaledPrimeVariableValue_pos {k : ℕ} (A : IntegerTemplate k) (i j l : Fin k) {M : ℕ}
    (hM : A.primeSlopes j ≤ M) : 0 < scaledPrimeVariableValue A i j l M := by
  have hi : (0 : ℤ) < A.primeSlopes i := by exact_mod_cast A.primeSlopes_pos i
  have hj : (0 : ℤ) < A.primeSlopes j := by exact_mod_cast A.primeSlopes_pos j
  have hl : (0 : ℤ) < A.primeSlopes l := by exact_mod_cast A.primeSlopes_pos l
  have hMZ : (A.primeSlopes j : ℤ) ≤ M := by exact_mod_cast hM
  have hprod := mul_pos hj hi
  have hnonneg := mul_nonneg hl.le (sub_nonneg.mpr hMZ)
  unfold scaledPrimeVariableValue scaledPrimeVariableIntercept primeVariableIntercept
  nlinarith only [hprod, hnonneg]

theorem scaledPrimeVariableValue_natAbs_le {k : ℕ} (A : IntegerTemplate k) (i j l : Fin k) {M : ℕ}
    (hM : A.primeSlopes j ≤ M) :
    (scaledPrimeVariableValue A i j l M).natAbs ≤ A.modulus * M + A.modulus ^ 2 := by
  have hbound (a : Fin k) : (A.primeSlopes a : ℤ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus a)
  have hfirst := mul_le_mul_of_nonneg_right (hbound l) (by positivity : (0 : ℤ) ≤ M)
  have hsecond := mul_le_mul (hbound j) (hbound i) (by positivity) (by positivity)
  have hsub := mul_nonneg (show (0 : ℤ) ≤ A.primeSlopes j by positivity) (show (0 : ℤ) ≤ A.primeSlopes l by positivity)
  have hb : scaledPrimeVariableValue A i j l M ≤ (A.modulus : ℤ) * M + (A.modulus : ℤ) ^ 2 := by
    unfold scaledPrimeVariableValue scaledPrimeVariableIntercept primeVariableIntercept
    nlinarith only [hfirst, hsecond, hsub]
  have he : ((scaledPrimeVariableValue A i j l M).natAbs : ℤ) = scaledPrimeVariableValue A i j l M := by
    rw [Int.natCast_natAbs, abs_of_nonneg (scaledPrimeVariableValue_pos A i j l hM).le]
  exact_mod_cast (he.symm ▸ hb)

/-- After U=A_j*u, every original BFM divisor label divides the literal affine
factor A_l*U*v+A_j*(A_i-A_l) used by the Type II divisor-control weight. -/
theorem scaled_outer_labels_divide {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j l : Fin k)
    (d f : Fin k → ℕ) (q outer v : ℕ) (houter : A.primeSlopes j ∣ outer)
    (hc : rootCRTCompatible A U j d f q)
    (hprod : (outer / A.primeSlopes j) * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
      [MOD primeModulus A U i (addSiftingDivisor d j q) f]) :
    (d l : ℤ) ∣ scaledPrimeVariableValue A i j l (outer * v) ∧
      (f l : ℤ) ∣ scaledPrimeVariableValue A i j l (outer * v) := by
  have hlabels := root_original_labels_divide_primeVariableValue A U i j l d f q _ hc hprod
  have hM : outer * v = A.primeSlopes j * ((outer / A.primeSlopes j) * v) := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' houter]
  rw [hM, scaledPrimeVariableValue_mul]
  exact ⟨dvd_mul_of_dvd_right hlabels.1 _, dvd_mul_of_dvd_right hlabels.2 _⟩

attribute [local irreducible] sieveDimension M26

theorem scaledPrimeVariableValue_cube_bound_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i j l : Fin sieveDimension)
    {M : ℕ} (hM : A.primeSlopes j ≤ M) (hMN : (M : ℝ) ≤ N ^ (2 : ℕ)) :
    ((scaledPrimeVariableValue A i j l M).natAbs : ℝ) ≤ N ^ (3 : ℕ) := by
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
      _ ≤ _ := by gcongr <;> norm_num
  have hCsq : C ≤ N ^ (2 : ℕ) := by
    calc
      _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = _ := Real.rpow_natCast N 2
  calc
    _ ≤ (A.modulus : ℝ) * M + (A.modulus : ℝ) ^ 2 := by exact_mod_cast scaledPrimeVariableValue_natAbs_le A i j l hM
    _ ≤ C * N ^ (2 : ℕ) + C ^ 2 := by gcongr
    _ ≤ C * N ^ (2 : ℕ) + C * N ^ (2 : ℕ) := by
      gcongr
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hCsq hC0
    _ = 2 * C * N ^ (2 : ℕ) := by ring
    _ ≤ C * C * N ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hC0) (by positivity)
    _ = N ^ ((1 / 1000 : ℝ) + 1 / 1000 + 2) := by
      dsimp [C]
      rw [← Real.rpow_add hN0, ← Real.rpow_natCast N 2, ← Real.rpow_add hN0]
      norm_num
    _ ≤ N ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = _ := Real.rpow_natCast N 3

end

end Erdos287.PairPrimeMoment
