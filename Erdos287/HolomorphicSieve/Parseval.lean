module

public import Erdos287.HolomorphicSieve.Hilbert
public import Erdos287.HolomorphicSieve.HeightMass
public import Mathlib.NumberTheory.ModularForms.Cusps

/-! Native q-expansion coefficients and their true Petersson height estimate. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare UpperHalfPlane
open scoped MatrixGroups

lemma one_mem_strictPeriods (N : ℕ) :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp only [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples 1

def qCoefficient {N k : ℕ} (f : Forms N k) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

lemma qCoefficient_add {N k : ℕ} (f g : Forms N k) (n : ℕ) :
    qCoefficient (f + g) n = qCoefficient f n + qCoefficient g n := by
  unfold qCoefficient
  change (qExpansion 1 ((f : UpperHalfPlane → ℂ) + g)).coeff n = _
  rw [show qExpansion 1 (f + g) = qExpansion 1 f + qExpansion 1 g from
    ModularForm.qExpansion_add zero_lt_one (one_mem_strictPeriods N) f g]
  simp only [map_add]

lemma qCoefficient_smul {N k : ℕ} (c : ℂ) (f : Forms N k) (n : ℕ) :
    qCoefficient (c • f) n = c * qCoefficient f n := by
  unfold qCoefficient
  change (qExpansion 1 (c • (f : UpperHalfPlane → ℂ))).coeff n = _
  rw [show qExpansion 1 (c • f) = c • qExpansion 1 f from
    ModularForm.qExpansion_smul zero_lt_one (one_mem_strictPeriods N) c f]
  simp only [map_smul, smul_eq_mul]

def qCoefficientLinear {N k : ℕ} (n : ℕ) : Forms N k →ₗ[ℂ] ℂ where
  toFun f := qCoefficient f n
  map_add' f g := qCoefficient_add f g n
  map_smul' c f := qCoefficient_smul c f n

lemma finite_qCoefficient_parseval {N k : ℕ} [NeZero N] (f : Forms N k) (I : Finset ℕ)
    {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)) ≤
      ∫ x in Ico (0 : ℝ) 1, ‖f (ofComplex ⟨x, y⟩)‖ ^ 2 := by
  have hh := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp zero_lt_one
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods N))
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hy
  have heval (x : ℝ) :
      (⟨(x : ℂ) + y * UpperHalfPlane.I, by simpa using hy⟩ : UpperHalfPlane) = ofComplex ⟨x, y⟩ := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp
  simp only [qCoefficient, div_one, inv_one, one_mul, heval] at hh ⊢
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Ico_eq_integral_Ioc] at hh
  exact sum_le_hasSum I (fun _ _ => by positivity) hh

lemma heightDensity_weighted {N m : ℕ} (f : Forms N (m + 2)) {y : ℝ} (hy : 0 < y) :
    heightDensity (weighted (m + 2) f) y =
      y ^ m * ∫ x in Ico (0 : ℝ) 1, ‖f (ofComplex ⟨x, y⟩)‖ ^ 2 := by
  unfold heightDensity
  have him (x : ℝ) : (ofComplex (⟨x, y⟩ : ℂ)).im = y := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  simp_rw [norm_weighted_sq, him]
  rw [integral_const_mul]
  have he : 1 / y ^ 2 * y ^ (m + 2) = y ^ m := by
    rw [pow_add]
    field_simp
  simp only [← mul_assoc, he]

lemma finite_qCoefficient_height_le {N m : ℕ} [NeZero N] (f : Forms N (m + 2)) (I : Finset ℕ)
    {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 * (y ^ m * Real.exp (-(4 * Real.pi * n * y))) ≤
      heightDensity (weighted (m + 2) f) y := by
  rw [heightDensity_weighted f hy]
  have hh := mul_le_mul_of_nonneg_left (finite_qCoefficient_parseval f I hy)
    (pow_nonneg hy.le m)
  rw [Finset.mul_sum] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro n hn
  ring

end

end Erdos287.HolomorphicSieve
