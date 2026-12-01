import Erdos287.RootDistributionReduction.CombinedBVConnection

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def discreteLogMass (L R : ℕ) : ℝ := ∑ m ∈ Ioc L R, (Real.log m)⁻¹

theorem discreteLogMass_nonneg (L R : ℕ) : 0 ≤ discreteLogMass L R :=
  sum_nonneg (fun m hm ↦ inv_nonneg.mpr (Real.log_natCast_nonneg m))

theorem finiteAbelTransform_linear_logMass (L R : ℕ) (hLR : L ≤ R) :
    finiteAbelTransform L R (fun t ↦ (((t : ℝ) - L : ℝ) : ℂ)) = (discreteLogMass L R : ℂ) := by
  let G : ℕ → ℂ := fun t ↦ ∑ m ∈ Ioc L t, (1 : ℂ)
  have hG (t : ℕ) (ht : t ∈ Icc L R) : (((t : ℝ) - L : ℝ) : ℂ) = G t := by
    have hLt := (mem_Icc.mp ht).1
    simp only [G, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hLt,
      Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [finiteAbelTransform_congr_on_Icc L R hLR _ G hG]
  have hp := finite_partial_summation (fun _ : ℕ ↦ (1 : ℂ)) (fun t ↦ (Real.log t : ℂ)⁻¹) L R hLR
  simp only [one_mul] at hp
  unfold finiteAbelTransform
  simp only [LinearMap.coe_mk, AddHom.coe_mk, G, div_eq_mul_inv]
  rw [← hp]
  simp only [discreteLogMass, complex_finset_sum, Complex.ofReal_inv]

theorem canonicalWindowLogMass_eq_sum {k : ℕ} (A : IntegerTemplate k) (i : Fin k)
    (L R : ℕ) (hLR : L ≤ R) :
    canonicalWindowLogMass A i L R = (discreteLogMass (A.primeForm i L) (A.primeForm i R) : ℂ) := by
  apply finiteAbelTransform_linear_logMass
  change A.primeSlopes i * L + 1 ≤ A.primeSlopes i * R + 1
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1

theorem discreteLogMass_le (L R : ℕ) (hLR : L ≤ R) (hlogL : 1 ≤ Real.log L) :
    discreteLogMass L R ≤ ((R : ℝ) - L) / Real.log L := by
  have hL0 : 0 < L := by
    by_contra hh
    have hz := Nat.eq_zero_of_not_pos hh
    rw [hz, Nat.cast_zero, Real.log_zero] at hlogL
    linarith only [hlogL]
  have hlogL0 : 0 < Real.log L := zero_lt_one.trans_le hlogL
  calc
    _ ≤ ∑ _m ∈ Ioc L R, (Real.log L)⁻¹ := by
      apply sum_le_sum
      intro m hm
      have hLm := (mem_Ioc.mp hm).1.le
      have hlog : Real.log L ≤ Real.log m := Real.log_le_log (by exact_mod_cast hL0) (by exact_mod_cast hLm)
      exact (inv_le_inv₀ (hlogL0.trans_le hlog) hlogL0).mpr hlog
    _ = _ := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hLR]; ring

attribute [local irreducible] sieveDimension M26

theorem canonicalWindowLogMass_norm_le_M26 (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) :
    ‖canonicalWindowLogMass A i L R‖ ≤ (A.primeSlopes i : ℝ) * ((R : ℝ) - L) / Real.log N := by
  have hstart : N ≤ (A.primeForm i L : ℝ) := hNL.trans (by exact_mod_cast (SinglePrimeMoment.primeForm_gt_variable A i L).le)
  have hlogN := one_le_log_of_M26_quarter_le hN
  have hlogStart := hlogN.trans (Real.log_le_log (pos_of_M26_quarter_le hN) hstart)
  have hform : A.primeForm i L ≤ A.primeForm i R := by
    change A.primeSlopes i * L + 1 ≤ A.primeSlopes i * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  rw [canonicalWindowLogMass_eq_sum A i L R hLR, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (discreteLogMass_nonneg _ _)]
  apply (discreteLogMass_le _ _ hform hlogStart).trans
  have hnum : (A.primeForm i R : ℝ) - A.primeForm i L = (A.primeSlopes i : ℝ) * ((R : ℝ) - L) := by
    simp only [IntegerTemplate.primeForm, IntegerTemplate.primeSlopes]
    push_cast
    ring
  rw [hnum]
  exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hLR)))
    (zero_lt_one.trans_le hlogN) (Real.log_le_log (pos_of_M26_quarter_le hN) hstart)

end

end Erdos287.PairPrimeMoment
