import Erdos287.ClassicalDI.SharedShort.Deletion.Support
import Erdos287.RootDistributionReduction.TypeIIWeightEnvelope

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem region_column_divisor_le {ι : Type*} (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain) (col : Bool) :
    ((z.column col).divisors.card : ℝ) ≤
      dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root (z.column col) := by
  rw [absColumnWeight_eq_prod]
  have hsingle : ((R.factorValue z col (.inl 0)).divisors.card : ℝ) ≤
      ∏ j ∈ dispersionFactorSet R.factors, ((R.factorValue z col j).divisors.card : ℝ) := by
    calc
      _ = ∏ j ∈ ({Sum.inl (0 : Fin 2)} : Finset (Fin 2 ⊕ ι)), ((R.factorValue z col j).divisors.card : ℝ) := by simp
      _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.mpr (by simp [dispersionFactorSet]))
        (fun _ _ ↦ Nat.cast_nonneg _) (fun j hj hnot ↦ one_le_divisor_card (R.factorValue_ne_zero hz col hj))
  simpa only [Generic.Region.factorValue, dispersionValue, Sum.elim_inl, ite_true, Int.natAbs_natCast] using hsingle

theorem region_coreWeight_le {ι : Type*} (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain) :
    (z.1.divisors.card : ℝ) * z.2.1.divisors.card * z.2.2.1.divisors.card * z.2.2.2.divisors.card ≤
      R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have h₁ := region_column_divisor_le R hz false
  have h₂ := region_column_divisor_le R hz true
  change _ ≤ (z.1.divisors.card : ℝ) * z.2.1.divisors.card *
    dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root z.2.2.1 *
      dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root z.2.2.2
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity)
    (mul_nonneg (by positivity) ((Nat.cast_nonneg _).trans h₁))

theorem region_four_divisor_power_le {ι : Type*} (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain)
    {u H : ℕ} (hu : u ∣ z.1) (h16 : 16 ≤ R.exponent) (hH : 2 * H ≤ R.exponent) :
    (u.divisors.card : ℝ) ^ 16 * (z.2.1.divisors.card : ℝ) ^ (2 * H) *
      (z.2.2.1.divisors.card : ℝ) ^ 8 * (z.2.2.2.divisors.card : ℝ) ^ 8 ≤ R.indexWeight z := by
  have hU0 := (region_column_pos R hz false).1.ne'
  have hS0 := (region_short_pos R hz).ne'
  have hv₁0 : z.2.2.1 ≠ 0 := (region_column_pos R hz false).2.ne'
  have hv₂0 : z.2.2.2 ≠ 0 := (region_column_pos R hz true).2.ne'
  have hcount : (u.divisors.card : ℝ) ≤ z.1.divisors.card := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hU0 hu)
  have hU : (u.divisors.card : ℝ) ^ 16 ≤ (z.1.divisors.card : ℝ) ^ R.exponent :=
    (pow_le_pow_left₀ (by positivity) hcount 16).trans (pow_le_pow_right₀ (one_le_divisor_card hU0) h16)
  have hS := pow_le_pow_right₀ (one_le_divisor_card hS0) hH
  have h8 : 8 ≤ R.exponent := by omega
  have hv₁ := pow_le_pow_right₀ (one_le_divisor_card hv₁0) h8
  have hv₂ := pow_le_pow_right₀ (one_le_divisor_card hv₂0) h8
  calc
    _ ≤ (z.1.divisors.card : ℝ) ^ R.exponent * (z.2.1.divisors.card : ℝ) ^ R.exponent *
        (z.2.2.1.divisors.card : ℝ) ^ R.exponent * (z.2.2.2.divisors.card : ℝ) ^ R.exponent := by
      exact mul_le_mul (mul_le_mul (mul_le_mul hU hS (by positivity) (by positivity)) hv₁
        (by positivity) (by positivity)) hv₂ (by positivity) (by positivity)
    _ = ((z.1.divisors.card : ℝ) * z.2.1.divisors.card * z.2.2.1.divisors.card * z.2.2.2.divisors.card) ^ R.exponent := by
      simp only [mul_pow]
    _ ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ R.exponent :=
      pow_le_pow_left₀ (by positivity) (region_coreWeight_le R hz) _
    _ = _ := rfl

theorem hb_wf_row_weight_envelope {ι : Type*} (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain)
    (U j B : ℕ) (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (t : Finset (Fin (HeathBrown.factors U j).length)) (c a u H : ℕ)
    (hu : u ∣ z.1) (g : ArithmeticFunction ℂ)
    (hg : ∀ short, ‖g short‖ ≤ (short.divisors.card : ℝ) ^ H)
    (h16 : 16 ≤ R.exponent) (hH : 2 * H ≤ R.exponent) :
    ‖(dyadicArithmeticFactor (hbBoxLeft U j box t) c u : ℂ)‖ ^ 2 *
      ‖squarefreeArithmeticFactor g z.2.1‖ ^ 2 *
      ‖(dyadicArithmeticFactor (hbBoxRight U j box t) a z.2.2.1 : ℂ) *
        star (dyadicArithmeticFactor (hbBoxRight U j box t) a z.2.2.2 : ℂ)‖ ≤
      (1 + Real.log (2 * (B : ℝ))) ^ 32 * R.indexWeight z := by
  have h₁ := hb_product_box_coefficient_norm U j B hB hj hj4 box hbox t c a u z.2.2.1
  have h₂ := hb_product_box_coefficient_norm U j B hB hj hj4 box hbox t c a u z.2.2.2
  have hg' := (squarefreeArithmeticFactor_norm g z.2.1).trans (hg z.2.1)
  have hpair := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
  have hgsq := pow_le_pow_left₀ (norm_nonneg _) hg' 2
  rw [← pow_mul] at hgsq
  have htotal := mul_le_mul hpair hgsq (sq_nonneg _) (by positivity)
  have hrearrange :
      ‖(dyadicArithmeticFactor (hbBoxLeft U j box t) c u : ℂ)‖ ^ 2 *
        ‖squarefreeArithmeticFactor g z.2.1‖ ^ 2 *
        ‖(dyadicArithmeticFactor (hbBoxRight U j box t) a z.2.2.1 : ℂ) *
          star (dyadicArithmeticFactor (hbBoxRight U j box t) a z.2.2.2 : ℂ)‖ ≤
      (1 + Real.log (2 * (B : ℝ))) ^ 32 *
        ((u.divisors.card : ℝ) ^ 16 * (z.2.1.divisors.card : ℝ) ^ (2 * H) *
          (z.2.2.1.divisors.card : ℝ) ^ 8 * (z.2.2.2.divisors.card : ℝ) ^ 8) := by
    generalize (1 + Real.log (2 * (B : ℝ))) = K at *
    convert htotal using 1
    · simp only [norm_mul, norm_star, pow_two]
      ring
    · ring

  exact hrearrange.trans (mul_le_mul_of_nonneg_left (region_four_divisor_power_le R hz hu h16 hH) (by positivity))

def hbWFExternalWeight (dilation U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (t : Finset (Fin (HeathBrown.factors U j).length)) (c a : ℕ) (g : ArithmeticFunction ℂ) (z : Generic.Index) : ℝ := by
  classical
  exact if dilation ∣ z.1 then
    ‖(dyadicArithmeticFactor (hbBoxLeft U j box t) c (z.1 / dilation) : ℂ)‖ ^ 2 *
      ‖squarefreeArithmeticFactor g z.2.1‖ ^ 2 *
      ‖(dyadicArithmeticFactor (hbBoxRight U j box t) a z.2.2.1 : ℂ) *
        star (dyadicArithmeticFactor (hbBoxRight U j box t) a z.2.2.2 : ℂ)‖ else 0

theorem hbWFExternalWeight_nonneg (dilation U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (t : Finset (Fin (HeathBrown.factors U j).length)) (c a : ℕ) (g : ArithmeticFunction ℂ) (z : Generic.Index) :
    0 ≤ hbWFExternalWeight dilation U j box t c a g z := by
  classical
  unfold hbWFExternalWeight
  split_ifs <;> positivity

theorem hbWFExternalWeight_le {ι : Type*} (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain)
    (dilation U j B : ℕ) (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (t : Finset (Fin (HeathBrown.factors U j).length)) (c a H : ℕ) (g : ArithmeticFunction ℂ)
    (hg : ∀ short, ‖g short‖ ≤ (short.divisors.card : ℝ) ^ H)
    (h16 : 16 ≤ R.exponent) (hH : 2 * H ≤ R.exponent) :
    hbWFExternalWeight dilation U j box t c a g z ≤
      (1 + Real.log (2 * (B : ℝ))) ^ 32 * R.indexWeight z := by
  classical
  unfold hbWFExternalWeight
  split_ifs with hdiv
  · have heq := Nat.mul_div_cancel' hdiv
    have hu : z.1 / dilation ∣ z.1 := by
      refine ⟨dilation, ?_⟩
      calc
        z.1 = dilation * (z.1 / dilation) := heq.symm
        _ = (z.1 / dilation) * dilation := mul_comm _ _
    exact hb_wf_row_weight_envelope R hz U j B hB hj hj4 box hbox t c a _ H hu g hg h16 hH
  · exact mul_nonneg (by positivity) (R.weight_nonneg _ _ _ _)

theorem hb_external_norm_identity {k n : ℕ} (A : IntegerTemplate k) (preCutoff : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f g : ArithmeticFunction ℂ)
    (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (t : Finset (Fin (HeathBrown.factors U j).length)) (c a : ℕ) (z : Generic.Index) (d : LabelRole → ℕ) :
    let α := (dyadicArithmeticFactor (hbBoxLeft U j box t) c (z.1 / A.primeSlopes (e (.inl 1))) : ℂ)
    let β₁ := (dyadicArithmeticFactor (hbBoxRight U j box t) a z.2.2.1 : ℂ)
    let β₂ := (dyadicArithmeticFactor (hbBoxRight U j box t) a z.2.2.2 : ℂ)
    ‖(((‖α‖ ^ 2 * ‖squarefreeArithmeticFactor g z.2.1‖ ^ 2 : ℝ) : ℂ) * (β₁ * star β₂)) *
      scaledRootPairLabelCoefficient A preCutoff e lam f z d‖ =
      hbWFExternalWeight (A.primeSlopes (e (.inl 1))) U j box t c a g z *
        ‖scaledRootPairLabelCoefficient A preCutoff e lam f z d‖ := by
  classical
  dsimp only
  by_cases hdiv : A.primeSlopes (e (.inl 1)) ∣ z.1
  · unfold hbWFExternalWeight
    rw [ite_eq_left hdiv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  · have hc : scaledRootPairLabelCoefficient A preCutoff e lam f z d = 0 := by
      unfold scaledRootPairLabelCoefficient
      exact ite_eq_right hdiv
    rw [hc, mul_zero, norm_zero]
    unfold hbWFExternalWeight
    rw [ite_eq_right hdiv, zero_mul]


end
end Erdos287.ClassicalDI.SharedShort.Deletion
