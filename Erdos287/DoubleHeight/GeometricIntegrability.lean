module

public import Erdos287.KuznetsovRadial.GeometricProfile

/-! Absolute integrability of the actual geometric convolution for compact positive probes. -/

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial

set_option backward.isDefEq.respectTransparency false

def geometricSupportBox (l U k x : ℝ) : Set (ℝ × ℝ) :=
  Icc l U ×ˢ Icc (-(x ^ 2 / (l * k) + 1)) (x ^ 2 / (l * k) + 1)

lemma geometricProfileKernel_support {g h : ℝ → ℂ} {l U k V α β x : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ r, g r ≠ 0 → l ≤ r ∧ r ≤ U) (hhcut : ∀ z, h z ≠ 0 → k ≤ z ∧ z ≤ V)
    {p : ℝ × ℝ} (hp : geometricProfileKernel g h α β x p.1 p.2 ≠ 0) : p ∈ geometricSupportBox l U k x := by
  have hg : g p.1 ≠ 0 := by
    intro hz
    exact hp (by simp only [geometricProfileKernel, hz, zero_mul, zero_smul, smul_zero])
  have hh : h (x ^ 2 / (p.1 * (1 + p.2 ^ 2))) ≠ 0 := by
    intro hz
    exact hp (by simp only [geometricProfileKernel, hz, map_zero, mul_zero, zero_mul, zero_smul, smul_zero])
  have hr := hgcut _ hg
  have hz := (hhcut _ hh).1
  have hpos : 0 < p.1 := hl.trans_le hr.1
  have hden := (le_div_iff₀ (mul_pos hpos (by positivity : (0 : ℝ) < 1 + p.2 ^ 2))).mp hz
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.1 hk.le) (sq_nonneg p.2)
  have hsq : p.2 ^ 2 ≤ x ^ 2 / (l * k) := by
    apply (le_div_iff₀ (mul_pos hl hk)).mpr
    nlinarith [mul_pos hk hpos]
  have hR : 0 ≤ x ^ 2 / (l * k) := div_nonneg (sq_nonneg x) (mul_pos hl hk).le
  have habs : |p.2| ≤ x ^ 2 / (l * k) + 1 := by nlinarith [sq_abs p.2, sq_nonneg (|p.2| - 1)]
  exact ⟨hr, abs_le.mp habs⟩

lemma continuousOn_geometricProfileKernel {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k α β x : ℝ} (hl : 0 < l) :
    ContinuousOn (fun p : ℝ × ℝ => geometricProfileKernel g h α β x p.1 p.2) (geometricSupportBox l U k x) := by
  have hr : ∀ p ∈ geometricSupportBox l U k x, p.1 ≠ 0 := fun p hp => (hl.trans_le hp.1.1).ne'
  have hsqrt : ∀ p ∈ geometricSupportBox l U k x, Real.sqrt (1 + p.2 ^ 2) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden : ∀ p ∈ geometricSupportBox l U k x, p.1 * (1 + p.2 ^ 2) ≠ 0 :=
    fun p hp => mul_ne_zero (hr p hp) (by positivity)
  have hz : ContinuousOn (fun p : ℝ × ℝ => x ^ 2 / (p.1 * (1 + p.2 ^ 2))) (geometricSupportBox l U k x) :=
    continuousOn_const.div (continuous_fst.continuousOn.mul
      ((continuous_const.add (continuous_snd.pow 2)).continuousOn)) hden
  have hfactor : ContinuousOn (fun p : ℝ × ℝ => 1 / (p.1 * Real.sqrt (1 + p.2 ^ 2))) (geometricSupportBox l U k x) :=
    continuousOn_const.div (continuous_fst.continuousOn.mul
      ((Real.continuous_sqrt.comp (continuous_const.add (continuous_snd.pow 2))).continuousOn))
        (fun p hp => mul_ne_zero (hr p hp) (hsqrt p hp))
  have hreal : ContinuousOn (fun p : ℝ × ℝ => p.2 * (α * p.1 + β * (x ^ 2 / (p.1 * (1 + p.2 ^ 2)))))
      (geometricSupportBox l U k x) := continuous_snd.continuousOn.mul
    ((continuousOn_const.mul continuous_fst.continuousOn).add (continuousOn_const.mul hz))
  have hphase : ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((2 * Real.pi * Complex.I) *
      (((p.2 * (α * p.1 + β * (x ^ 2 / (p.1 * (1 + p.2 ^ 2))))) : ℝ) : ℂ))) (geometricSupportBox l U k x) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hreal))
  exact hfactor.smul (((hg.comp continuous_fst).continuousOn.mul
    (Complex.continuous_conj.comp_continuousOn (hh.comp_continuousOn hz))).mul hphase)

theorem integrable_geometricProfileKernel {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V α β x : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ r, g r ≠ 0 → l ≤ r ∧ r ≤ U) (hhcut : ∀ z, h z ≠ 0 → k ≤ z ∧ z ≤ V) :
    Integrable (fun p : ℝ × ℝ => geometricProfileKernel g h α β x p.1 p.2) := by
  have hc : IsCompact (geometricSupportBox l U k x) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn (fun p : ℝ × ℝ => geometricProfileKernel g h α β x p.1 p.2)
      (geometricSupportBox l U k x) (volume : Measure (ℝ × ℝ)) :=
    (continuousOn_geometricProfileKernel hg hh hl).integrableOn_compact hc
  apply hi.integrable_of_forall_notMem_eq_zero
  intro p hp
  by_contra hn
  exact hp (geometricProfileKernel_support hl hk hgcut hhcut hn)

end
end Erdos287.DoubleHeight
