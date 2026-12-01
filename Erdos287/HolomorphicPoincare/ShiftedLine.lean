module

public import Erdos287.HolomorphicPoincare.GaussianBounds
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-! Actual holomorphic integer-translate kernels and their local uniform convergence. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Set Filter
open scoped Manifold Topology

def shiftedLineKernel (n : ℕ) (c s : ℝ) (k : ℤ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp (lineParameter n c / ((z : ℂ) + (s : ℂ) + k)) *
    ((z : ℂ) + (s : ℂ) + k) ^ (-(2 : ℤ))

lemma shiftedLineKernel_eq (n : ℕ) (c s : ℝ) (k : ℤ) (z : UpperHalfPlane) :
    shiftedLineKernel n c s k z = holomorphicLineKernel n c z.im ((z.re + k) + s) := by
  have he : linePoint z.im ((z.re + (k : ℝ)) + s) = (z : ℂ) + (s : ℂ) + k := by
    apply Complex.ext <;> simp [linePoint] <;> ring
  simp only [shiftedLineKernel, holomorphicLineKernel, he]

lemma shiftedLineKernel_mdifferentiable (n : ℕ) (c s : ℝ) (k : ℤ) :
    MDiff (shiftedLineKernel n c s k) := by
  have hD : MDiff (fun z : UpperHalfPlane => (z : ℂ) + (s : ℂ) + k) :=
    (mdifferentiable_coe.add mdifferentiable_const).add mdifferentiable_const
  have hn (z : UpperHalfPlane) : (z : ℂ) + (s : ℂ) + k ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.ofReal_im,
      Complex.intCast_im, add_zero, Complex.zero_im] at hh
    exact z.im_ne_zero hh
  have hA : MDiff (fun z : UpperHalfPlane => lineParameter n c / ((z : ℂ) + (s : ℂ) + k)) :=
    mdifferentiable_const.div hD hn
  have hExp := Complex.differentiable_exp.mdifferentiable.comp hA
  have hh := hExp.div (hD.pow 2) (fun z => pow_ne_zero _ (hn z))
  convert hh using 1
  funext z
  simp only [shiftedLineKernel, Function.comp_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply,
    zpow_neg, zpow_ofNat, div_eq_mul_inv]

lemma norm_shiftedLineKernel_le (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ)
    (k : ℤ) (z : UpperHalfPlane) :
    ‖shiftedLineKernel n c s k z‖ ≤ 1 / (((z.re + k) + s) ^ 2 + z.im ^ 2) := by
  rw [shiftedLineKernel_eq]
  have hh := norm_lineExp_le_one n hc z.im_pos ((z.re + k) + s)
  rw [holomorphicLineKernel, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans_eq
    (by rw [norm_line_reciprocal_two z.im_pos, one_div])

lemma summable_int_cauchy : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) := by
  have hs := (EisensteinSeries.linear_right_summable Complex.I 1
    (by norm_num : (2 : ℤ) ≤ 2)).norm
  have he (k : ℤ) : ‖Complex.I + (k : ℂ)‖ ^ 2 = 1 + (k : ℝ) ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, pow_two]
    ring
  simpa only [zpow_ofNat, norm_inv, norm_pow, Int.cast_one, one_mul, he] using hs


lemma shifted_cauchy_majorant {A b x y s : ℝ} (hb : 0 < b)
    (hx : |x| ≤ A) (hy : b ≤ y) (k : ℤ) :
    1 / (((x + k) + s) ^ 2 + y ^ 2) ≤
      (2 + (1 + 2 * (max A 0 + |s|) ^ 2) / b ^ 2) * (1 + (k : ℝ) ^ 2)⁻¹ := by
  let L : ℝ := max A 0 + |s|
  let t : ℝ := (x + k) + s
  let Q : ℝ := t ^ 2 + y ^ 2
  have hL : |x + s| ≤ L := (show |x + s| ≤ |x| + |s| by
    simpa only [Real.norm_eq_abs] using norm_add_le x s).trans
    (add_le_add ((hx.trans (le_max_left A 0))) le_rfl)
  have hX : (x + s) ^ 2 ≤ L ^ 2 := by
    nlinarith [sq_abs (x + s), abs_nonneg (x + s)]
  have hk : (k : ℝ) ^ 2 ≤ 2 * t ^ 2 + 2 * L ^ 2 := by
    dsimp only [t]
    nlinarith [sq_nonneg (((x + (k : ℝ)) + s) + (x + s))]
  have hQ : 0 < Q := by dsimp only [Q]; have := hb.trans_le hy; positivity
  have hQb : b ^ 2 ≤ Q := by dsimp only [Q]; nlinarith [sq_nonneg t, sq_nonneg (y - b)]
  have hC : 1 + 2 * L ^ 2 ≤ ((1 + 2 * L ^ 2) / b ^ 2) * Q := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
    exact mul_le_mul_of_nonneg_left hQb (by positivity)
  have hmajor : 1 + (k : ℝ) ^ 2 ≤ (2 + (1 + 2 * L ^ 2) / b ^ 2) * Q := by
    dsimp only [Q]
    nlinarith [sq_nonneg y]
  rw [← div_eq_mul_inv]
  exact (div_le_div_iff₀ hQ (by positivity : 0 < 1 + (k : ℝ) ^ 2)).mpr
    (by simpa only [one_mul, L, Q, t] using hmajor)

theorem shiftedLineKernel_summable (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ)
    (z : UpperHalfPlane) : Summable (fun k : ℤ => shiftedLineKernel n c s k z) := by
  apply (summable_int_cauchy.mul_left
    (2 + (1 + 2 * (max |z.re| 0 + |s|) ^ 2) / z.im ^ 2)).of_norm_bounded
  intro k
  exact (norm_shiftedLineKernel_le n hc s k z).trans
    (shifted_cauchy_majorant z.im_pos (le_refl |z.re|) (le_refl z.im) k)

def shiftedLineSeries (n : ℕ) (c s : ℝ) (z : UpperHalfPlane) : ℂ :=
  ∑' k : ℤ, shiftedLineKernel n c s k z

theorem shiftedLine_tendstoLocallyUniformly (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    TendstoLocallyUniformly
      (fun J : Finset ℤ => fun z => ∑ k ∈ J, shiftedLineKernel n c s k z)
      (shiftedLineSeries n c s) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, b, hb, hKb⟩ := subset_verticalStrip_of_isCompact hK
  apply tendstoUniformlyOn_tsum (hu := summable_int_cauchy.mul_left
    (2 + (1 + 2 * (max A 0 + |s|) ^ 2) / b ^ 2))
  intro k z hz
  exact (norm_shiftedLineKernel_le n hc s k z).trans
    (shifted_cauchy_majorant hb (hKb hz).1 (hKb hz).2 k)

theorem shiftedLineSeries_mdifferentiable (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    MDiff (shiftedLineSeries n c s) := by
  have hh : TendstoLocallyUniformlyOn
      (fun J : Finset ℤ => ↑ₕ(fun z => ∑ k ∈ J, shiftedLineKernel n c s k z))
      (↑ₕ(shiftedLineSeries n c s)) atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _
      (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact shiftedLine_tendstoLocallyUniformly n hc s
    · exact fun _ _ => Set.mem_univ _
  rw [mdifferentiable_iff]
  apply hh.differentiableOn _ isOpen_upperHalfPlaneSet
  apply Eventually.of_forall
  intro J
  apply DifferentiableOn.fun_sum
  intro k hk
  exact mdifferentiable_iff.mp (shiftedLineKernel_mdifferentiable n c s k)

end

end Erdos287.HolomorphicPoincare
