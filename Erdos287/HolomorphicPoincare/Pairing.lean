module

public import Erdos287.HolomorphicPoincare.Unfolding

/-! Exact Fourier coefficient pairing for genuine native holomorphic Poincaré cusp forms. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups

lemma seed_eq_qParam_pow (n : ℕ) (z : UpperHalfPlane) :
    seed n z = Function.Periodic.qParam 1 (z : ℂ) ^ n := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  simp only [seed, Complex.ofReal_one, div_one, mul_assoc]

lemma conj_seed_eq_exp_div (n : ℕ) (z : UpperHalfPlane) :
    conj (seed n z) = (Real.exp (-(4 * Real.pi * n * z.im)) : ℂ) / seed n z := by
  have hsq : Real.exp (-2 * Real.pi * n * z.im) ^ 2 =
      Real.exp (-(4 * Real.pi * n * z.im)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have he : conj (seed n z) * seed n z = (Real.exp (-(4 * Real.pi * n * z.im)) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_seed, hsq]
  exact (eq_div_iff (Complex.exp_ne_zero _)).mpr he

lemma horizontal_seed_pairing {N k : ℕ} [NeZero N] (n : ℕ) (f : Forms N k) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, conj (seed n (ofComplex (⟨x, y⟩ : ℂ))) *
      f (ofComplex (⟨x, y⟩ : ℂ))) =
      (Real.exp (-(4 * Real.pi * n * y)) : ℂ) * qCoefficient f n := by
  have hpoint (x : ℝ) :
      (⟨(x : ℂ) + y * UpperHalfPlane.I, by simpa using hy⟩ : UpperHalfPlane) =
        ofComplex (⟨x, y⟩ : ℂ) := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp
  have him (x : ℝ) : (ofComplex (⟨x, y⟩ : ℂ)).im = y := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  have hc := qExpansion_coeff_eq_intervalIntegral zero_lt_one
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods N))
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) n hy
  have hcomplex (x : ℝ) : (x : ℂ) + y * UpperHalfPlane.I = (⟨x, y⟩ : ℂ) := by
    apply Complex.ext <;> simp
  simp only [Complex.ofReal_one, div_one, one_div_one, one_mul, hpoint, hcomplex] at hc
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Ico_eq_integral_Ioc] at hc
  have he (x : ℝ) :
      conj (seed n (ofComplex (⟨x, y⟩ : ℂ))) * f (ofComplex (⟨x, y⟩ : ℂ)) =
        (Real.exp (-(4 * Real.pi * n * y)) : ℂ) *
          (1 / Function.Periodic.qParam 1 (⟨x, y⟩ : ℂ) ^ n *
            f (ofComplex (⟨x, y⟩ : ℂ))) := by
    rw [conj_seed_eq_exp_div, him, seed_eq_qParam_pow,
      ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    simp only [UpperHalfPlane.coe_mk, div_eq_mul_inv, one_mul, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => he x), integral_const_mul]
  apply congrArg (fun z => (Real.exp (-(4 * Real.pi * n * y)) : ℂ) * z)
  have hpoint₂ (x : ℝ) : ofComplex (⟨x, y⟩ : ℂ) = (⟨⟨x, y⟩, hy⟩ : UpperHalfPlane) :=
    ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy
  simpa only [qCoefficient, hpoint₂] using hc.symm

lemma horizontal_petersson_seed_pairing {N w : ℕ} [NeZero N] (hw : 1 ≤ w) (n : ℕ)
    (f : Forms N (2 * w)) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, (1 / y ^ 2 : ℝ) •
      petersson (2 * w : ℕ) (seed n) f (ofComplex (⟨x, y⟩ : ℂ))) =
      ((y ^ (2 * w - 2) * Real.exp (-(4 * Real.pi * n * y)) : ℝ) : ℂ) *
        qCoefficient f n := by
  have him (x : ℝ) : (ofComplex (⟨x, y⟩ : ℂ)).im = y := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  have hpow : y ^ (2 * w) = y ^ (2 * w - 2) * y ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 2 * w)]
  have he (x : ℝ) : (1 / y ^ 2 : ℝ) •
      petersson (2 * w : ℕ) (seed n) f (ofComplex (⟨x, y⟩ : ℂ)) =
        (y ^ (2 * w - 2) : ℂ) *
          (conj (seed n (ofComplex (⟨x, y⟩ : ℂ))) * f (ofComplex (⟨x, y⟩ : ℂ))) := by
    simp only [petersson, him, zpow_natCast, Complex.real_smul]
    push_cast
    have hec := congrArg Complex.ofReal hpow
    push_cast at hec
    rw [hec]
    field_simp [show (y : ℂ) ≠ 0 by exact_mod_cast hy.ne']
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => he x), integral_const_mul,
    horizontal_seed_pairing n f hy]
  push_cast
  ring

lemma scaled_powerExp_integral_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), y ^ m * Real.exp (-(a * y))) =
      (m.factorial : ℝ) / a ^ (m + 1) := by
  have he (y : ℝ) : y ^ m * Real.exp (-(a * y)) =
      (a ^ m)⁻¹ * powerExp m (a * y) := by
    simp only [powerExp, mul_pow]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => he y), integral_const_mul,
    integral_comp_mul_left_Ioi (powerExp m) 0 ha, mul_zero, smul_eq_mul,
    powerExp_integral, pow_succ]
  ring

/-- The complete Fourier/Petersson pairing, with the classical exact Gamma normalization. -/
theorem peterssonVector_inner_eq_qCoefficient {N w n : ℕ} [NeZero N]
    (hw : 2 ≤ w) (hn : 0 < n) (f : Forms N (2 * w)) :
    inner ℂ (peterssonVector (cuspForm (N := N) hw hn)) (peterssonVector f) =
      (((2 * w - 2).factorial : ℝ) / (4 * Real.pi * n) ^ (2 * w - 1) : ℝ) *
        qCoefficient f n := by
  rw [peterssonVector_inner_unfold, integral_standardStrip_eq_iterated
    (integrableOn_petersson_seed_standardStrip hw hn f)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
    horizontal_petersson_seed_pairing (by omega) n f hy), integral_mul_const,
    integral_complex_ofReal, scaled_powerExp_integral_Ioi (2 * w - 2) (by positivity : (0 : ℝ) < 4 * Real.pi * n)]
  have he : 2 * w - 2 + 1 = 2 * w - 1 := by omega
  rw [he]

end

end Erdos287.HolomorphicPoincare
