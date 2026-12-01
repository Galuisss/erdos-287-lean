import Erdos287.RootDistributionReduction.RootPhases

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

def templateRootDifference {k : ℕ} (A : IntegerTemplate k) (i j : Fin k) : ℤ :=
  (A.primeSlopes j : ℤ) - A.primeSlopes i

/-- The short sifting modulus has the fixed root A_j-A_i after the prime
variable change. This root is independent of the CRT residue and of q. -/
theorem root_product_congruence_fixed {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q u v : ℕ) (hc : rootCRTCompatible A U j d f q)
    (hprod : u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
      [MOD primeModulus A U i (addSiftingDivisor d j q) f]) :
    ((A.primeSlopes j * u * v : ℕ) : ZMod q) = (templateRootDifference A i j : ZMod q) := by
  let r := rootCRTResidue A U j d f q
  have hroot := (rootCRTResidue_spec A U j d f q hc r).mpr (Nat.ModEq.refl r)
  have hjq : q ∣ A.primeForm j r := (addSiftingDivisor_root_iff A d f j q r).mp hroot.2 |>.1
  have hzero : (A.primeForm j r : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hjq
  have hmod := hprod.of_dvd (siftingDivisor_dvd_primeModulus A U d f i j q)
  have hcast : ((u * v : ℕ) : ZMod q) = (A.primeForm i r : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hid : (A.primeSlopes j : ZMod q) * (A.primeForm i r : ZMod q) -
      (A.primeSlopes i : ZMod q) * (A.primeForm j r : ZMod q) =
        (templateRootDifference A i j : ZMod q) := by
    simp only [templateRootDifference, Int.cast_sub, Int.cast_natCast, IntegerTemplate.primeForm,
      IntegerTemplate.primeSlopes, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  rw [hzero, mul_zero, sub_zero] at hid
  calc
    _ = (A.primeSlopes j : ZMod q) * ((u * v : ℕ) : ZMod q) := by push_cast; ring
    _ = _ := by rw [hcast]; exact hid

theorem fixed_template_root_isUnit {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q : ℕ) (hij : i ≠ j) (hdi : d i = 1) (hfi : f i = 1)
    (hc : rootCRTCompatible A U j d f q) : IsUnit (templateRootDifference A i j : ZMod q) := by
  let r := rootCRTResidue A U j d f q
  have hroot := (rootCRTResidue_spec A U j d f q hc r).mpr (Nat.ModEq.refl r)
  have hjq : q ∣ A.primeForm j r := (addSiftingDivisor_root_iff A d f j q r).mp hroot.2 |>.1
  have hAj : (A.primeSlopes j).Coprime q := A.slope_coprime_of_divisor j hjq
  have ha := rootCRTResidue_prime_coprime A U i j d f q hij hdi hfi hc
  have haq : (A.primeForm i r).Coprime q :=
    Nat.Coprime.of_dvd_right (siftingDivisor_dvd_primeModulus A U d f i j q) ha
  have hfixed := root_product_congruence_fixed A U i j d f q 1 (A.primeForm i r) hc
    (by simpa only [one_mul] using Nat.ModEq.refl (A.primeForm i r))
  have hunit := ((ZMod.isUnit_iff_coprime _ _).mpr hAj).mul ((ZMod.isUnit_iff_coprime _ _).mpr haq)
  simp only [Nat.cast_mul, Nat.cast_one, mul_one] at hfixed
  exact hfixed ▸ hunit

theorem rootCRT_sifting_pos {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (j : Fin k)
    (d f : Fin k → ℕ) (q : ℕ) (hc : rootCRTCompatible A U j d f q) : 0 < q := by
  have hj := hc.1 j
  by_contra hq
  have hq0 : q = 0 := Nat.eq_zero_of_not_pos hq
  simp only [hq0, addSiftingDivisor, Function.update_self, Nat.lcm_zero_right, Nat.lcm_zero_left] at hj
  exact Nat.lt_irrefl 0 hj

/-- Actual HB rows live in the fixed-root progression used by Type II
deletions. The full enlarged CRT congruence remains in the coefficient. -/
theorem hbCongruenceBilinear_eq_fixed_root_domain {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q : ℕ) (hc : rootCRTCompatible A U j d f q)
    (s : Finset ℕ) (b l : ℕ) (selection : HBSelection) :
    hbCongruenceBilinear s b l selection (primeModulus A U i (addSiftingDivisor d j q) f)
        (A.primeForm i (rootCRTResidue A U j d f q)) =
      ∑ u ∈ Finset.Icc 1 (s.sup id),
        ∑ v ∈ AffineDivisorMean.dispersionProgression 0 (s.sup id) (A.primeSlopes j * u) q
            (templateRootDifference A i j),
          if u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
            [MOD primeModulus A U i (addSiftingDivisor d j q) f] then
              hbGroupedCoefficient s b l selection u v else 0 := by
  classical
  have hbox : Finset.Ioc 0 (0 + s.sup id) = Finset.Icc 1 (s.sup id) := by
    ext v
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  unfold hbCongruenceBilinear
  apply Finset.sum_congr rfl
  intro u hu
  unfold AffineDivisorMean.dispersionProgression
  rw [hbox, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hp : u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
      [MOD primeModulus A U i (addSiftingDivisor d j q) f]
  · have hfixed := root_product_congruence_fixed A U i j d f q u v hc hp
    simp only [hp, hfixed, ite_true]
  · simp only [hp, ite_false, ite_self]

theorem hb_fixed_root_row_square {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q u : ℕ) (hc : rootCRTCompatible A U j d f q)
    (s : Finset ℕ) (b l : ℕ) (selection : HBSelection) :
    let Q := primeModulus A U i (addSiftingDivisor d j q) f
    let a := A.primeForm i (rootCRTResidue A U j d f q)
    let row := ∑ v ∈ Finset.Icc 1 (s.sup id), if u * v ≡ a [MOD Q] then hbGroupedCoefficient s b l selection u v else 0
    row * star row =
      ∑ v₁ ∈ AffineDivisorMean.dispersionProgression 0 (s.sup id) (A.primeSlopes j * u) q (templateRootDifference A i j),
        ∑ v₂ ∈ AffineDivisorMean.dispersionProgression 0 (s.sup id) (A.primeSlopes j * u) q (templateRootDifference A i j),
          (if u * v₁ ≡ a [MOD Q] then hbGroupedCoefficient s b l selection u v₁ else 0) *
            star (if u * v₂ ≡ a [MOD Q] then hbGroupedCoefficient s b l selection u v₂ else 0) := by
  classical
  dsimp only
  have hrow : (∑ v ∈ Finset.Icc 1 (s.sup id),
      if u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
        [MOD primeModulus A U i (addSiftingDivisor d j q) f] then hbGroupedCoefficient s b l selection u v else 0) =
      ∑ v ∈ AffineDivisorMean.dispersionProgression 0 (s.sup id) (A.primeSlopes j * u) q (templateRootDifference A i j),
        if u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
          [MOD primeModulus A U i (addSiftingDivisor d j q) f] then hbGroupedCoefficient s b l selection u v else 0 := by
    have hbox : Finset.Ioc 0 (0 + s.sup id) = Finset.Icc 1 (s.sup id) := by
      ext v
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    unfold AffineDivisorMean.dispersionProgression
    rw [hbox, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hp : u * v ≡ A.primeForm i (rootCRTResidue A U j d f q)
        [MOD primeModulus A U i (addSiftingDivisor d j q) f]
    · simp only [hp, root_product_congruence_fixed A U i j d f q u v hc hp, ite_true]
    · simp only [hp, ite_false, ite_self]
  rw [hrow, star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mul_sum]

end

end Erdos287.PairPrimeMoment
