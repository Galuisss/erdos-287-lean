import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.PointCube
import Erdos287.ClassicalDI.TypeI.Smoothing.PrefixRamanujan

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def prefixDensityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (L : Finset ℕ) (T S : ℕ) : ℝ :=
  ∑ d ∈ L, ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then
    ‖squarefreeArithmeticFactor g s‖ * ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
      actualSplitRootDensityMass A e N hN f s aux r else 0

theorem unitWFCoprimePrefixPoint_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) (hm : 1 ≤ m) :
    ‖Dispersion.GammaFactored.unitWFCoprimePrefixPoint A e N hN f g P T S K D m‖ ≤
      wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
        (SieveModel.markedCoefficients e N hN) f g ((Icc 1 D).filter (· ≤ K)) (Icc 1 T) (Icc 1 S) m +
      prefixDensityMass A e N hN f g ((Icc 1 D).filter (· ≤ K)) T S := by
  classical
  have hrow (r s : ℕ) :
      ‖∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        if (r * s, aux) ∈ P then Dispersion.GammaFactored.unitLabelPoint A e N hN f s aux r m else 0‖ ≤
      ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        (‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (SieveModel.markedCoefficients e N hN) f s m 1 aux r‖ +
            actualSplitRootDensityMass A e N hN f s aux r) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro aux ha
    by_cases hp : (r * s, aux) ∈ P
    · rw [ite_eq_left hp]
      exact unitLabelPoint_bound A e N hN f s aux r m hm
    · rw [ite_eq_right hp, norm_zero]
      exact add_nonneg (norm_nonneg _) (actualSplitRootDensityMass_nonneg A e N hN f s aux r)
  unfold Dispersion.GammaFactored.unitWFCoprimePrefixPoint
  apply (norm_sum_le _ _).trans
  trans ∑ d ∈ (Icc 1 D).filter (· ≤ K), ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S,
    if d ∣ r ∧ d ∣ s then ‖squarefreeArithmeticFactor g s‖ *
      ((∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (SieveModel.markedCoefficients e N hN) f s m 1 aux r‖) +
        ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
          actualSplitRootDensityMass A e N hN f s aux r) else 0
  · apply sum_le_sum
    intro d hd
    have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul]
    apply ((mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans_eq (one_mul _)).trans
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro r hr
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro s hs
    by_cases hdiv : d ∣ r ∧ d ∣ s
    · rw [ite_eq_left hdiv, ite_eq_left hdiv, norm_mul]
      have hh := mul_le_mul_of_nonneg_left (hrow r s) (norm_nonneg (squarefreeArithmeticFactor g s))
      simpa only [sum_add_distrib] using hh
    · rw [ite_eq_right hdiv, ite_eq_right hdiv, norm_zero]
  · unfold wfCommonDivisorPointMass prefixDensityMass
    rw [← sum_add_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro d hd
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    split_ifs <;> ring



theorem prefixDensityMass_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T S K D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    prefixDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
      ((Icc 1 D).filter (· ≤ K)) T S ≤ N ^ (8 * DITail.omega) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  let F := fun d : ℕ => ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then
    ‖squarefreeArithmeticFactor g s‖ * ∑ aux ∈ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
        actualSplitRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f s aux r else 0
  have hF (d : ℕ) : 0 ≤ F d := by
    apply sum_nonneg; intro r hr; apply sum_nonneg; intro s hs
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => actualSplitRootDensityMass_nonneg _ _ _ _ _ _ _ _)
    · exact le_refl _
  have hR := positive_label_reciprocal_sum_M26 (Threshold.legacy_quarter_le hN) (Icc 1 T)
    (fun r hr => ⟨(mem_Icc.mp hr).1, (show (r : ℝ) ≤ T by exact_mod_cast (mem_Icc.mp hr).2).trans hT⟩)
  have hS' := positive_label_reciprocal_sum_M26 (Threshold.legacy_quarter_le hN) (Icc 1 S)
    (fun s hs => ⟨(mem_Icc.mp hs).1, (show (s : ℝ) ≤ S by exact_mod_cast (mem_Icc.mp hs).2).trans hS⟩)
  have hone : F 1 ≤ N ^ (7 * DITail.omega) := by
    calc
      _ ≤ ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S,
          N ^ (5 / (10 : ℝ) ^ 18) * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ := by
        dsimp only [F]
        apply sum_le_sum; intro r hr; apply sum_le_sum; intro s hs
        simp only [one_dvd, and_self, ite_true]
        exact actualSplitRootDensityMass_aux_mean_M0 A e hN f g hf hg r s
          (mem_Icc.mp hr).1 (mem_Icc.mp hs).1
          ((show (r : ℝ) ≤ T by exact_mod_cast (mem_Icc.mp hr).2).trans hT)
          ((show (s : ℝ) ≤ S by exact_mod_cast (mem_Icc.mp hs).2).trans hS)
          ((show ((r * s : ℕ) : ℝ) ≤ (T * S : ℕ) by exact_mod_cast (Nat.mul_le_mul (mem_Icc.mp hr).2 (mem_Icc.mp hs).2)).trans hTS)
      _ = N ^ (5 / (10 : ℝ) ^ 18) * (∑ r ∈ Icc 1 T, (r : ℝ)⁻¹) * (∑ s ∈ Icc 1 S, (s : ℝ)⁻¹) := by
        simp only [sum_mul, mul_sum]
        exact sum_comm
      _ ≤ N ^ (5 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; norm_num [DITail.omega]
  have htail : (∑ d ∈ Ioc 1 D, F d) ≤ N ^ (7 * DITail.omega) := by
    simpa only [wfCommonDivisorDensityMass, F, Nat.cast_one, div_one,
      show 7 * DITail.omega = 7 / (10 : ℝ) ^ 18 by norm_num [DITail.omega]] using
      actual_wfCommonDivisorDensityMass_M0 A e hN f g hf hg T S 1 D hT hS hTS (by norm_num)
  have hsub : (Icc 1 D).filter (· ≤ K) ⊆ insert 1 (Ioc 1 D) := by
    intro d hd
    have hh := mem_Icc.mp (mem_filter.mp hd).1
    by_cases he : d = 1
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_Ioc.mpr ⟨by omega, hh.2⟩))
  have htwo : (2 : ℝ) ≤ N ^ DITail.omega := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  calc
    _ ≤ ∑ d ∈ insert 1 (Ioc 1 D), F d := sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hF d)
    _ = F 1 + ∑ d ∈ Ioc 1 D, F d := sum_insert (by simp)
    _ ≤ 2 * N ^ (7 * DITail.omega) := by linarith only [hone, htail]
    _ ≤ N ^ DITail.omega * N ^ (7 * DITail.omega) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem unitWFCoprimePrefixPoint_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (T S K D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (m : ℕ) (hm : 1 ≤ m) (hmN : (m : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖Dispersion.GammaFactored.unitWFCoprimePrefixPoint A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      f g P T S K D m‖ ≤ N ^ (10 * DITail.omega) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hH : 2 * (10 ^ 18 + 6) + 3 ≤ sieveDimension :=
    ((by norm_num [rootControlExponent] : 2 * (10 ^ 18 + 6) + 3 ≤ 2 * rootControlExponent).trans rootControlExponent_bound).trans Threshold.dimension_ge_legacy
  apply (unitWFCoprimePrefixPoint_bound A e N _ f g P T S K D m hm).trans
  calc
    _ ≤ N ^ (9 * DITail.omega) + N ^ (8 * DITail.omega) := add_le_add
      (actual_wfCommonDivisorPointMass_cube_M0 A e hD hN f g hf hg hH _ _ _ m hm hmN)
      (prefixDensityMass_bound_M0 A e hN f g hf hg T S K D hT hS hTS)
    _ ≤ 2 * N ^ (9 * DITail.omega) := by
      have hh := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega] : 8 * DITail.omega ≤ 9 * DITail.omega)
      linarith only [hh]
    _ ≤ N ^ DITail.omega * N ^ (9 * DITail.omega) := by
      gcongr
      apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
      simp only [pow_one]
      linarith only [Threshold.one_le_log_of_quarter_le hN]
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end
end Erdos287.ClassicalDI.TypeI
