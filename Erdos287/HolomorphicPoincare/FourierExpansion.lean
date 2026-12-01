module

public import Erdos287.HolomorphicPoincare.Pairing
public import Erdos287.MaassPoincare.RowDecomposition

/-! Absolutely convergent horizontal Fourier expansion over the actual cusp cosets. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare EisensteinSeries
open scoped MatrixGroups ModularForm ComplexConjugate

lemma norm_phase (m : ℤ) (x : ℝ) : ‖phase m x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma conj_phase (m : ℤ) (x : ℝ) : conj (phase m x) = phase (-m) x := by
  simp only [phase, ← Complex.exp_conj, map_mul, map_intCast,
    Complex.conj_ofReal, map_ofNat, Complex.conj_I, Int.cast_neg]
  congr 1
  ring

lemma conj_seed_horocycle (n : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    conj (seed n (horocyclePoint x y hy)) =
      (Real.exp (-2 * Real.pi * n * y) : ℂ) * phase (-(n : ℤ)) x := by
  rw [seed_eq_maass]
  change conj ((Real.exp (-2 * Real.pi * n * y) : ℂ) * phase (n : ℤ) x) = _
  rw [map_mul, Complex.conj_ofReal, conj_phase]

lemma summable_integral_norm_fourierTerm {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun q : CuspCoset N => ∫ x in Ioc (0 : ℝ) 1,
      ‖term w n q (horocyclePoint x y hy) * phase (-m) x‖) := by
  let bound : CuspCoset N → ℝ := fun q =>
    r ⟨⟨1, y⟩, hy⟩ ^ (-(2 * w : ℕ) : ℝ) * ‖rowVector q‖ ^ (-(2 * w : ℕ) : ℝ)
  have hk : (2 : ℝ) < (2 * w : ℕ) := by exact_mod_cast (by omega : 2 < 2 * w)
  have hs : Summable bound :=
    ((summable_one_div_norm_rpow hk).comp_injective (rowVector_injective (N := N))).mul_left _
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro q
  have hc : Continuous (fun x => term w n q (horocyclePoint x y hy) * phase (-m) x) :=
    ((term_mdifferentiable w n q).continuous.comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, bound q := by
      apply setIntegral_mono_on (hc.norm.integrableOn_Ioc) (integrable_const _) measurableSet_Ioc
      intro x hx
      rw [norm_mul, norm_phase, mul_one]
      apply norm_term_le_verticalStrip
      simpa only [mem_verticalStrip_iff, horocyclePoint_re, horocyclePoint_im] using
        (show |x| ≤ 1 ∧ y ≤ y from ⟨abs_le.mpr ⟨by linarith [hx.1], hx.2⟩, le_refl y⟩)
    _ = _ := by simp

lemma fourierCoefficient_series {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N w n) m hy =
      ∑' q : CuspCoset N, fourierCoefficient (term w n q) m hy := by
  have hint (q : CuspCoset N) :
      IntegrableOn (fun x => term w n q (horocyclePoint x y hy) * phase (-m) x)
        (Ioc (0 : ℝ) 1) :=
    (((term_mdifferentiable w n q).continuous.comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)).integrableOn_Ioc
  simp only [fourierCoefficient,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1,
        ∑' q : CuspCoset N, term w n q (horocyclePoint x y hy) * phase (-m) x := by
      congr 1
      funext x
      exact (tsum_mul_right : (∑' q : CuspCoset N,
        term w n q (horocyclePoint x y hy) * phase (-m) x) =
          (∑' q : CuspCoset N, term w n q (horocyclePoint x y hy)) * phase (-m) x).symm
    _ = _ := (integral_tsum_of_summable_integral_norm hint
      (summable_integral_norm_fourierTerm hw n m hy)).symm

lemma summable_fourierCoefficient_term {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun q : CuspCoset N => fourierCoefficient (term w n q) m hy) := by
  apply Summable.of_norm
  apply (summable_integral_norm_fourierTerm hw n m hy).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro q
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact norm_integral_le_integral_norm _

lemma fourierCoefficient_native {N k : ℕ} [NeZero N] (f : HolomorphicSieve.Forms N k)
    (m : ℕ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient f m hy =
      (Real.exp (-2 * Real.pi * m * y) : ℂ) * HolomorphicSieve.qCoefficient f m := by
  have hp (x : ℝ) : ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy :=
    ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy
  have hh := horizontal_seed_pairing m f hy
  simp_rw [hp, conj_seed_horocycle] at hh
  rw [show (fun x => (Real.exp (-2 * Real.pi * m * y) : ℂ) * phase (-(m : ℤ)) x *
      f (horocyclePoint x y hy)) = fun x => (Real.exp (-2 * Real.pi * m * y) : ℂ) *
        (f (horocyclePoint x y hy) * phase (-(m : ℤ)) x) by funext x; ring,
    integral_const_mul] at hh
  apply mul_left_cancel₀ (show (Real.exp (-2 * Real.pi * m * y) : ℂ) ≠ 0 by
    exact_mod_cast (Real.exp_ne_zero _))
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Ico_eq_integral_Ioc, hh]
  have he : Real.exp (-(4 * Real.pi * m * y)) =
      Real.exp (-2 * Real.pi * m * y) * Real.exp (-2 * Real.pi * m * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, Complex.ofReal_mul, mul_assoc]

end

end Erdos287.HolomorphicPoincare
