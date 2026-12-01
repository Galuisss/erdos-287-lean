module

public import Erdos287.MaassPoincare.EffectiveCusp
public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! The actual weighted cusp forms and their Petersson density. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory MaassPoincare UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

abbrev Forms (N k : ℕ) :=
  CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)

def weighted (k : ℕ) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * f z

lemma weighted_continuous (k : ℕ) {f : UpperHalfPlane → ℂ} (hf : Continuous f) :
    Continuous (weighted k f) := by
  unfold weighted
  fun_prop (disch := simp [UpperHalfPlane.im_ne_zero])

lemma weighted_add (k : ℕ) (f g : UpperHalfPlane → ℂ) : weighted k (f + g) = weighted k f + weighted k g := by
  funext z
  simp only [weighted, Pi.add_apply, mul_add]

lemma weighted_smul (k : ℕ) (c : ℂ) (f : UpperHalfPlane → ℂ) :
    weighted k (c • f) = c • weighted k f := by
  funext z
  simp only [weighted, Pi.smul_apply, smul_eq_mul]
  ring

lemma halfPower_square (k : ℕ) (y : ℝ) (hy : 0 < y) : (y ^ ((k : ℝ) / 2)) ^ 2 = y ^ k := by
  rw [← Real.rpow_mul_natCast hy.le]
  norm_num only [Nat.cast_ofNat]
  have he : (k : ℝ) / 2 * (2 : ℝ) = k := by ring
  rw [he, Real.rpow_natCast]

lemma weighted_inner (k : ℕ) (f g : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    inner ℂ (weighted k f z) (weighted k g z) = petersson (k : ℤ) f g z := by
  calc
    _ = (((z.im ^ ((k : ℝ) / 2)) ^ 2 : ℝ) : ℂ) * (conj (f z) * g z) := by
      simp only [weighted, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    _ = _ := by
      rw [halfPower_square k z.im z.im_pos]
      simp only [petersson, zpow_natCast, Complex.ofReal_pow]
      ring

lemma weighted_norm_sq (k : ℕ) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    ‖weighted k f z‖ ^ 2 = (petersson (k : ℤ) f f z).re := by
  rw [← weighted_inner]
  simpa only [RCLike.re_to_complex] using
    (norm_sq_eq_re_inner (𝕜 := ℂ) (weighted k f z))

lemma norm_weighted_sq (k : ℕ) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    ‖weighted k f z‖ ^ 2 = z.im ^ k * ‖f z‖ ^ 2 := by
  rw [weighted, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos z.im_pos _), halfPower_square k z.im z.im_pos]

lemma weighted_norm_sq_gamma {N k : ℕ} (f : Forms N k) (g : CongruenceSubgroup.Gamma0 N)
    (z : UpperHalfPlane) : ‖weighted k f (g.val • z)‖ ^ 2 = ‖weighted k f z‖ ^ 2 := by
  have hmem : (g.val : GL (Fin 2) ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨g.val, g.property, rfl⟩
  have hh := SlashInvariantFormClass.petersson_smul (f := f) (f' := f) (τ := z) hmem
  rw [weighted_norm_sq, weighted_norm_sq]
  exact congrArg Complex.re hh

lemma weighted_norm_sq_invariant {N k : ℕ} (f : Forms N k) (g : effectiveGamma0 N)
    (z : UpperHalfPlane) : ‖weighted k f (g • z)‖ ^ 2 = ‖weighted k f z‖ ^ 2 := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective N g
  rw [gammaEffectiveProjection_smul]
  exact weighted_norm_sq_gamma f γ z

end

end Erdos287.HolomorphicSieve
