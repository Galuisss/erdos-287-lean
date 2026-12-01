import Erdos287.HolomorphicPoincare.GaussianModuli
import Erdos287.MaassPoincare.MixedFiniteModuli

/-! Uniform all-modulus control of the actual mixed weight-two Gaussian blocks. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory MaassPoincare UpperHalfPlane CuspNormalizer

set_option backward.isDefEq.respectTransparency false

def mixedReciprocalFrequency {u v : ℕ} (n : ℕ) (q : MixedModulus u v) : ℤ :=
  (n : ℤ) * ((((ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹ : (ZMod (v * q.val))ˣ) : ZMod (v * q.val)).val : ℕ)

theorem mixedReciprocalFrequency_gcd {u v : ℕ} (n : ℕ) (q : MixedModulus u v) :
    Nat.gcd (v * q.val) (mixedReciprocalFrequency n q).natAbs = Nat.gcd (v * q.val) n := by
  let U : (ZMod (v * q.val))ˣ := (ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹
  have he := Nat.Coprime.gcd_mul_right_cancel n (ZMod.val_coe_unit_coprime U)
  simpa only [mixedReciprocalFrequency, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_comm, U] using he

theorem completionBudget_mixedReciprocalFrequency {u v : ℕ} (n : ℕ) (q : MixedModulus u v) :
    completionBudget (v * q.val) (mixedReciprocalFrequency n q) = completionBudget (v * q.val) n := by
  unfold completionBudget
  rw [mixedReciprocalFrequency_gcd, Int.natAbs_natCast]

def mixedGaussianModulusBlock {u v : ℕ} (hu : 0 < u) (n : ℕ) (ε : ℝ) (q : MixedModulus u v)
    (z : UpperHalfPlane) : ℂ :=
  (1 / (mixedRealModulus q : ℂ) ^ 2) * ∑' k : ℤ,
    reciprocalBlock (v * q.val) (mixedReciprocalFrequency n q)
      (gaussianLineKernel n (mixedRealModulus q) ε z.im) z.re k

theorem mixedRealModulus_ge_arithmetic {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v) :
    ((v * q.val : ℕ) : ℝ) ≤ mixedRealModulus q := by
  have hs : 1 ≤ Real.sqrt (u : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ u by exact_mod_cast hu)
  unfold mixedRealModulus
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hs

theorem norm_mixedGaussianModulusBlock_le {u v : ℕ} (hu : 0 < u) (n : ℕ) {ε b : ℝ}
    (hε : 0 ≤ ε) (hb : 0 < b) (q : MixedModulus u v) (z : UpperHalfPlane) (hz : b ≤ z.im) :
    ‖mixedGaussianModulusBlock hu n ε q z‖ ≤
      gaussianLineBudget n b * (completionBudget (v * q.val) n / (v * q.val : ℕ) ^ 2) := by
  have hc := mixedRealModulus_one_le hu q
  have hc0 := mixedRealModulus_ne_zero hu q
  have hq0 : (0 : ℝ) < (v * q.val : ℕ) := by exact_mod_cast q.property.1
  have hh := (reciprocalBlock_summable_norm_and_bound (v * q.val) (mixedReciprocalFrequency n q)
    (gaussianLineKernel_integrable n hc0 hε z.im_pos)
    (gaussianLineDerivative_integrable n hc0 hε z.im_pos)
    (hasDerivAt_gaussianLineKernel n (mixedRealModulus q) ε z.im_pos) z.re).2
  rw [completionBudget_mixedReciprocalFrequency] at hh
  have hmass := gaussianLine_mass_budget n hc hε hb hz
  have hB : 0 ≤ gaussianLineBudget n b := (by positivity : (0 : ℝ) ≤
      (∫ t : ℝ, ‖gaussianLineKernel n (mixedRealModulus q) ε z.im t‖) +
        2 * (∫ t : ℝ, ‖gaussianLineDerivative n (mixedRealModulus q) ε z.im t‖)).trans hmass
  rw [mixedGaussianModulusBlock, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one hc)]
  calc
    _ ≤ (1 / mixedRealModulus q ^ 2) * (completionBudget (v * q.val) n * gaussianLineBudget n b) :=
      mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hmass (completionBudget_nonneg _ _))) (by positivity)
    _ = gaussianLineBudget n b * (completionBudget (v * q.val) n / mixedRealModulus q ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (completionBudget_nonneg _ _)
      (sq_pos_of_pos hq0) (by nlinarith [mixedRealModulus_ge_arithmetic hu q])) hB

def mixedArithmeticModulus {u v : ℕ} (q : MixedModulus u v) : Modulus 1 :=
  ⟨v * q.val, q.property.1, one_dvd _⟩

theorem mixedArithmeticModulus_injective {u v : ℕ} (hv : 0 < v) :
    Function.Injective (mixedArithmeticModulus (u := u) (v := v)) := by
  intro q r he
  apply Subtype.ext
  have hh := congrArg Subtype.val he
  exact Nat.eq_of_mul_eq_mul_left hv hh

theorem summable_norm_mixedGaussianModulusBlock {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) (z : UpperHalfPlane) :
    Summable (fun q : MixedModulus u v => ‖mixedGaussianModulusBlock hu n ε q z‖) := by
  have hs := (summable_completionBudget_div_sq (N := 1) hn).comp_injective
    (mixedArithmeticModulus_injective (u := u) hv)
  apply (hs.mul_left (gaussianLineBudget n z.im)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro q
  exact norm_mixedGaussianModulusBlock_le hu n hε z.im_pos q z le_rfl

end
end Erdos287.HolomorphicPoincare
