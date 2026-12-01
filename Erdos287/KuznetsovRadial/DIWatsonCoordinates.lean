import Erdos287.KuznetsovRadial.WatsonIdentity
import Erdos287.KuznetsovRadial.DIProfileCoordinates
import Erdos287.KuznetsovRadial.LogShear

/-! The actual DI rational convolution in Watson product coordinates. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

def diLogShift (p : ℝ × ℝ) : ℝ :=
  p.1 / 2 + Real.log (4 * Real.pi) + Real.log (Real.cosh p.2)

lemma continuous_diLogShift : Continuous diLogShift := by
  unfold diLogShift
  have h := (Real.continuous_cosh.comp continuous_snd).log
    (fun p : ℝ × ℝ => (Real.cosh_pos p.2).ne')
  exact ((continuous_fst.div_const 2).add continuous_const).add h

lemma exp_half_sum (R Z : ℝ) :
    Real.exp ((R + Z) / 2) = Real.sqrt (Real.exp R * Real.exp Z) := by
  have hs : Real.exp ((R + Z) / 2) ^ 2 = Real.exp R * Real.exp Z := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  nlinarith [Real.exp_pos ((R + Z) / 2), Real.sqrt_nonneg (Real.exp R * Real.exp Z),
    Real.sq_sqrt (mul_pos (Real.exp_pos R) (Real.exp_pos Z)).le]

lemma exp_diLogShift (R u Z : ℝ) :
    Real.exp (Z / 2 + diLogShift (R, u)) =
      4 * Real.pi * Real.sqrt (Real.exp R * Real.exp Z) * Real.cosh u := by
  rw [show Z / 2 + diLogShift (R, u) =
      (R + Z) / 2 + Real.log (4 * Real.pi) + Real.log (Real.cosh u) by
    unfold diLogShift; dsimp; ring,
    Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (Real.cosh_pos u), exp_half_sum]
  ring

lemma diLogHeight_shift (R u Z : ℝ) :
    diLogHeight (Real.exp (Z / 2 + diLogShift (R, u))) R u = Real.exp Z := by
  rw [diLogHeight, exp_diLogShift]
  have he : (Real.exp R) ≠ 0 := (Real.exp_pos R).ne'
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  nlinarith [Real.sq_sqrt (mul_pos (Real.exp_pos R) (Real.exp_pos Z)).le]

lemma sqrt_scaled_exp_product (R Z : ℝ) :
    2 * Real.sqrt ((2 * Real.pi * Real.exp R) * (2 * Real.pi * Real.exp Z)) =
      4 * Real.pi * Real.sqrt (Real.exp R * Real.exp Z) := by
  rw [show (2 * Real.pi * Real.exp R) * (2 * Real.pi * Real.exp Z) =
      (2 * Real.pi) ^ 2 * (Real.exp R * Real.exp Z) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

def diSpectralLogKernel (ν : ℂ) (g h : ℝ → ℂ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  BesselTransform.K (2 * ν) (Real.exp p.2) *
    diLogProfileKernel g h 1 (-1) (Real.exp p.2) p.1.1 p.1.2

def diProductLogKernel (ν : ℂ) (g h : ℝ → ℂ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  (g (Real.exp p.1.1) * conj (h (Real.exp p.2))) *
    watsonProductKernel ν (2 * Real.pi * Real.exp p.1.1) (2 * Real.pi * Real.exp p.2) p.1.2

/-- The nonlinear DI change of variables has exactly the Jacobian accounted for by `halfSkew`. -/
theorem diSpectralLogKernel_halfSkew (ν : ℂ) (g h : ℝ → ℂ) :
    (fun p => diSpectralLogKernel ν g h (halfSkew diLogShift p)) = diProductLogKernel ν g h := by
  ext p
  rcases p with ⟨⟨R, u⟩, Z⟩
  simp only [diSpectralLogKernel, halfSkew, diLogProfileKernel,
    diProductLogKernel, watsonProductKernel, one_mul, neg_one_mul]
  rw [diLogHeight_shift, exp_diLogShift, sqrt_scaled_exp_product]
  have hphase : (2 * Real.pi * Complex.I) *
      ((Real.sinh u * (Real.exp R - Real.exp Z) : ℝ) : ℂ) =
      Complex.I * (((2 * Real.pi * Real.exp R - 2 * Real.pi * Real.exp Z) *
        Real.sinh u : ℝ) : ℂ) := by push_cast; ring
  rw [show Real.exp R + -Real.exp Z = Real.exp R - Real.exp Z by ring, hphase]
  ring

theorem continuous_diSpectralLogKernel (ν : ℂ) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) : Continuous (diSpectralLogKernel ν g h) := by
  have hK : Continuous (fun X : ℝ => BesselTransform.K (2 * ν) (Real.exp X)) := by
    apply continuous_iff_continuousAt.mpr
    intro X
    exact ContinuousAt.comp (f := Real.exp) (BesselConnection.hasDerivAt_K _
      (Real.exp_pos X)).continuousAt (Real.continuous_exp.continuousAt)
  have hH : Continuous (fun p : (ℝ × ℝ) × ℝ => diLogHeight (Real.exp p.2) p.1.1 p.1.2) := by
    unfold diLogHeight
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro p
      exact mul_ne_zero (Real.exp_pos p.1.1).ne' (pow_ne_zero _ (Real.cosh_pos p.1.2).ne')
  have hKp := hK.comp (continuous_snd : Continuous (Prod.snd : (ℝ × ℝ) × ℝ → ℝ))
  have hhH := hh.comp hH
  unfold diSpectralLogKernel diLogProfileKernel
  fun_prop

theorem integrable_probe_exp {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) : Integrable (fun R : ℝ => g (Real.exp R)) := by
  apply (hg.comp Real.continuous_exp).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro R hR
  obtain ⟨hlR, hRU⟩ := hcut (Real.exp R) hR
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log hl hlR
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos R) hRU

end

end Erdos287.KuznetsovRadial
