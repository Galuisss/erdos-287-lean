module

public import Erdos287.HolomorphicPoincare.Convergence
public import Erdos287.HolomorphicPoincare.CuspDecay

/-! Genuine weight-two Gaussian regularization on the actual cusp cosets. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter
open scoped MatrixGroups ModularForm Topology

lemma height_smul {N : ℕ} (a : CongruenceSubgroup.Gamma0 N) (q : CuspCoset N)
    (z : UpperHalfPlane) : height q (a.val • z) = height (rightEquiv a q) z := by
  induction q using Quotient.inductionOn with | h g =>
    change height (mkCoset g) (a.val • z) = height (rightEquiv a (mkCoset g)) z
    simp only [height_mk, rightEquiv_mk, Subgroup.coe_mul, mul_smul]

lemma height_pos {N : ℕ} (q : CuspCoset N) (z : UpperHalfPlane) : 0 < height q z := by
  induction q using Quotient.inductionOn with | h g =>
    change 0 < height (mkCoset g) z
    rw [height_mk]
    exact (g.val • z).im_pos

lemma height_continuous {N : ℕ} (q : CuspCoset N) : Continuous (height q) := by
  induction q using Quotient.inductionOn with | h g =>
    change Continuous (height (mkCoset g))
    have he : height (mkCoset g) = fun z => (g.val • z).im := funext (height_mk g)
    rw [he]
    change Continuous (fun z : UpperHalfPlane => ((g.val : GL (Fin 2) ℝ) • z).im)
    exact continuous_im.comp (continuous_const_smul _)

lemma exp_neg_div_le {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    Real.exp (-ε / h) ≤ h / ε := by
  have ht : ε / h ≤ Real.exp (ε / h) := by linarith [Real.add_one_le_exp (ε / h)]
  have hi := one_div_le_one_div_of_le (div_pos hε hh) ht
  simpa only [Real.exp_neg, one_div, neg_div, inv_div] using hi

/-- A genuine weight-two Poincaré summand with a Gaussian decay factor at small image height.
For positive `ε` the full cusp-coset sum is absolutely convergent. -/
def gaussianTerm {N : ℕ} (n : ℕ) (ε : ℝ) (q : CuspCoset N) (z : UpperHalfPlane) : ℂ :=
  term 1 n q z * (Real.exp (-ε / height q z) : ℂ)

lemma gaussianTerm_slash {N : ℕ} (n : ℕ) (ε : ℝ) (a : CongruenceSubgroup.Gamma0 N)
    (q : CuspCoset N) :
    gaussianTerm n ε q ∣[(2 : ℤ)] a.val = gaussianTerm n ε (rightEquiv a q) := by
  funext z
  have hh := congrFun (term_slash 1 n a q) z
  simp only [Nat.reduceMul, Nat.cast_ofNat, ModularForm.SL_slash_apply] at hh
  simp only [ModularForm.SL_slash_apply, gaussianTerm, height_smul]
  calc
    _ = (term 1 n q (a.val • z) * denom a.val z ^ (-(2 : ℤ))) *
        (Real.exp (-ε / height (rightEquiv a q) z) : ℂ) := by ring
    _ = _ := by rw [hh]

lemma norm_gaussianTerm_le_weightFour {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    ‖gaussianTerm n ε q z‖ ≤ (z.im / ε) * ‖term 2 n q z‖ := by
  rw [gaussianTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (exp_neg_div_le hε (height_pos q z))
    (norm_nonneg (term 1 n q z))
  apply hh.trans_eq
  induction q using Quotient.inductionOn with | h g =>
    change ‖term 1 n (mkCoset g) z‖ * (height (mkCoset g) z / ε) =
      (z.im / ε) * ‖term 2 n (mkCoset g) z‖
    rw [height_mk, term_mk, term_mk]
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
    simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_natCast, norm_mul,
      norm_inv, norm_pow]
    field_simp
    ring

theorem summable_norm_gaussianTerm {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z : UpperHalfPlane) : Summable (fun q : CuspCoset N => ‖gaussianTerm n ε q z‖) := by
  apply ((summable_norm_term (w := 2) (by decide) n z).mul_left (z.im / ε)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  exact fun q => norm_gaussianTerm_le_weightFour n hε q z

theorem summable_gaussianTerm {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z : UpperHalfPlane) : Summable (fun q : CuspCoset N => gaussianTerm n ε q z) :=
  (summable_norm_gaussianTerm n hε z).of_norm

def gaussianSeries (N n : ℕ) (ε : ℝ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : CuspCoset N, gaussianTerm n ε q z

/-- Exact automorphy holds at every positive regularization parameter, before passage to a limit. -/
theorem gaussianSeries_slash_invariant {N : ℕ} (n : ℕ) (ε : ℝ)
    (a : CongruenceSubgroup.Gamma0 N) :
    gaussianSeries N n ε ∣[(2 : ℤ)] a.val = gaussianSeries N n ε := by
  funext z
  simp only [ModularForm.SL_slash_apply, gaussianSeries, ← tsum_mul_right]
  have hh (q : CuspCoset N) : gaussianTerm n ε q (a.val • z) *
      denom a.val z ^ (-(2 : ℤ)) = gaussianTerm n ε (rightEquiv a q) z := by
    simpa only [ModularForm.SL_slash_apply] using congrFun (gaussianTerm_slash n ε a q) z
  simp_rw [hh]
  exact (rightEquiv a).tsum_eq (fun q : CuspCoset N => gaussianTerm n ε q z)

def gaussianSlashInvariantForm (N n : ℕ) (ε : ℝ) :
    SlashInvariantForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun := gaussianSeries N n ε
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    exact gaussianSeries_slash_invariant n ε ⟨g, hg⟩

lemma gaussianTerm_continuous {N : ℕ} (n : ℕ) (ε : ℝ) (q : CuspCoset N) :
    Continuous (gaussianTerm n ε q) := by
  exact (term_mdifferentiable 1 n q).continuous.mul
    (Complex.continuous_ofReal.comp
      ((continuous_const.div (height_continuous q) (fun z => (height_pos q z).ne')).rexp))

lemma gaussianTerm_tendsto {N : ℕ} (n : ℕ) (q : CuspCoset N) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => gaussianTerm n ε q z) (𝓝 0) (𝓝 (term 1 n q z)) := by
  have hh : Continuous (fun ε : ℝ => gaussianTerm n ε q z) := by
    unfold gaussianTerm
    fun_prop
  simpa only [gaussianTerm, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one]
    using hh.continuousAt.tendsto (x := 0)

end

end Erdos287.HolomorphicPoincare
