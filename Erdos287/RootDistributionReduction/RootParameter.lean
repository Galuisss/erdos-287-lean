import Erdos287.RootDistributionReduction.ScaledPrimeFactors

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

def primeClassParameter {k : ℕ} (A : IntegerTemplate k) (i : Fin k) (m : ℕ) : ℕ :=
  (m - 1) / A.primeSlopes i

theorem primeClassParameter_reconstruction {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (d f : Fin k → ℕ) {m r : ℕ} (hm : 1 ≤ m)
    (hclass : m ≡ A.primeForm i r [MOD primeModulus A U i d f]) :
    A.primeForm i (primeClassParameter A i m) = m ∧
      primeClassParameter A i m ≡ r [MOD divisorModulus A U d f] := by
  have hbase : A.primeSlopes i ∣ primeModulus A U i d f := dvd_mul_right _ _
  have hmod := hclass.of_dvd hbase
  have hform : A.primeForm i r ≡ 1 [MOD A.primeSlopes i] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (A.primeSlopes i) r)).add_right 1
  have hdiv : A.primeSlopes i ∣ m - 1 :=
    Nat.modEq_zero_iff_dvd.mp ((hmod.trans hform).sub_right hm le_rfl)
  have heq : A.primeForm i (primeClassParameter A i m) = m := by
    change A.primeSlopes i * ((m - 1) / A.primeSlopes i) + 1 = m
    rw [Nat.mul_div_cancel' hdiv, Nat.sub_add_cancel hm]
  refine ⟨heq, ?_⟩
  rw [← heq] at hclass
  exact (primeForm_modEq_iff A U i d f _ r).mp hclass

/-- Every positive integer in the actual prime-variable CRT class has its
literal original parameter and all original affine divisibility constraints. -/
theorem primeClassParameter_root_conditions {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q m : ℕ) (hm : 1 ≤ m) (hc : rootCRTCompatible A U j d f q)
    (hclass : m ≡ A.primeForm i (rootCRTResidue A U j d f q)
      [MOD primeModulus A U i (addSiftingDivisor d j q) f]) :
    primeClassParameter A i m ≡ 0 [MOD preSieveModulus U A.modulus] ∧
      q ∣ A.primeForm j (primeClassParameter A i m) ∧
      ∀ l, Nat.lcm (d l) (f l) ∣ A.primeForm l (primeClassParameter A i m) := by
  have hparam := (primeClassParameter_reconstruction A U i (addSiftingDivisor d j q) f hm hclass).2
  have hroot := (rootCRTResidue_spec A U j d f q hc _).mpr hparam
  have hdiv := (addSiftingDivisor_root_iff A d f j q _).mp hroot.2
  exact ⟨hroot.1, hdiv.1, hdiv.2⟩

/-- After q=r*s and the long-variable change U=A_j*u, the r label divides
the exact quotient factor (U*v-Δ)/s of the Type II control weight. -/
theorem primeClass_factored_quotient {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (r s u v : ℕ) (hs : 0 < s) (hm : 1 ≤ u * v)
    (hc : rootCRTCompatible A U j d f (r * s))
    (hclass : u * v ≡ A.primeForm i (rootCRTResidue A U j d f (r * s))
      [MOD primeModulus A U i (addSiftingDivisor d j (r * s)) f]) :
    ∃ a : ℕ, 0 < a ∧
      ((((A.primeSlopes j * u * v : ℕ) : ℤ) - templateRootDifference A i j) / (s : ℤ)) =
        ((A.primeSlopes i * r * a : ℕ) : ℤ) := by
  let n := primeClassParameter A i (u * v)
  have hform := (primeClassParameter_reconstruction A U i (addSiftingDivisor d j (r * s)) f hm hclass).1
  have hroot := primeClassParameter_root_conditions A U i j d f (r * s) (u * v) hm hc hclass
  obtain ⟨a, ha⟩ := hroot.2.1
  have ha0 : 0 < a := by
    by_contra hn
    have hz : a = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, mul_zero] at ha
    exact (Nat.ne_of_gt ((Nat.zero_le n).trans_lt (primeForm_gt_variable A j n))) ha
  have hnum : (((A.primeSlopes j * u * v : ℕ) : ℤ) - templateRootDifference A i j) =
      (A.primeSlopes i : ℤ) * A.primeForm j n := by
    calc
      _ = primeVariableValue A i j (u * v) := by
        simp only [templateRootDifference, primeVariableValue, primeVariableIntercept, Nat.cast_mul]
        ring
      _ = _ := by rw [← hform, primeVariableValue_affine]
  refine ⟨a, ha0, ?_⟩
  calc
    _ = ((s : ℤ) * ((A.primeSlopes i * r * a : ℕ) : ℤ)) / (s : ℤ) := by
      congr 1
      rw [hnum, ha]
      push_cast
      ring
    _ = _ := Int.mul_ediv_cancel_left _ (by exact_mod_cast hs.ne')

theorem primeClass_quotient_divisibility {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (r s u v : ℕ) (hr : 0 < r) (hs : 0 < s) (hm : 1 ≤ u * v)
    (hc : rootCRTCompatible A U j d f (r * s))
    (hclass : u * v ≡ A.primeForm i (rootCRTResidue A U j d f (r * s))
      [MOD primeModulus A U i (addSiftingDivisor d j (r * s)) f]) :
    (r : ℤ) ∣ ((((A.primeSlopes j * u * v : ℕ) : ℤ) - templateRootDifference A i j) / (s : ℤ)) ∧
      0 < ((((A.primeSlopes j * u * v : ℕ) : ℤ) - templateRootDifference A i j) / (s : ℤ)) := by
  obtain ⟨a, ha, heq⟩ := primeClass_factored_quotient A U i j d f r s u v hs hm hc hclass
  rw [heq]
  constructor
  · exact_mod_cast (show r ∣ A.primeSlopes i * r * a from dvd_mul_of_dvd_left (dvd_mul_left r (A.primeSlopes i)) a)
  · exact_mod_cast Nat.mul_pos (Nat.mul_pos (A.primeSlopes_pos i) hr) ha

end

end Erdos287.PairPrimeMoment
