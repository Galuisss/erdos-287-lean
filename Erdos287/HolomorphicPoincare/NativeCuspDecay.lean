module

public import Erdos287.HolomorphicPoincare.SubquadraticCusp

/-! Arbitrary polynomial decay of every actual native cusp-form slash. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare HolomorphicSieve Filter
open scoped MatrixGroups ModularForm Topology

def nativePrincipalTranslatedForm {N k : ℕ} (f : Forms N k) (a : SL(2, ℤ)) :
    SlashInvariantForm (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) where
  toFun := (f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] a
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    have hconj := (CongruenceSubgroup.Gamma_normal N).conj_mem g hg a
    have hlevel : a * g * a⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
      (CongruenceSubgroup.Gamma_mem.mp hconj).2.2.1
    have he : a * g = (a * g * a⁻¹) * a := by group
    change ((f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] a) ∣[(k : ℤ)] g = _
    rw [← SlashAction.slash_mul, he, SlashAction.slash_mul]
    exact congrArg (fun F => F ∣[(k : ℤ)] a)
      (SlashInvariantForm.slash_action_eqn f _ ⟨a * g * a⁻¹, hlevel, rfl⟩)

lemma native_slash_exp_decay {N k : ℕ} [NeZero N] (f : Forms N k) (a : SL(2, ℤ)) :
    ((f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] a) =O[atImInfty]
      (fun z => Real.exp (-2 * Real.pi * z.im / N)) := by
  have hz := CuspFormClass.zero_at_infty_slash f a
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex (nativePrincipalTranslatedForm f a)
    (show (N : ℝ) ∈ (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods by
      simp only [CongruenceSubgroup.strictPeriods_Gamma]
      exact AddSubgroup.mem_zmultiples _)
  exact hz.exp_decay_atImInfty (by exact_mod_cast NeZero.pos N) hp
    ((ModularFormClass.holo f).slash _ _) hz.isBoundedAtImInfty

theorem native_slash_polynomial_decay {N k : ℕ} [NeZero N] (f : Forms N k)
    (a : SL(2, ℤ)) (r : ℝ) :
    Tendsto (fun z : UpperHalfPlane => z.im ^ r * ‖((f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] a) z‖)
      atImInfty (𝓝 0) := by
  have hnR : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r (2 * Real.pi / N)
    (by positivity)).comp (show Tendsto (fun z : UpperHalfPlane => z.im) atImInfty atTop from tendsto_comap)
  obtain ⟨C, hC, hb⟩ := (native_slash_exp_decay f a).norm_left.exists_pos
  apply squeeze_zero' (Filter.Eventually.of_forall (fun z => mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (norm_nonneg _))) _
    (by simpa only [mul_zero] using ht.const_mul C)
  filter_upwards [hb.bound] with z hz
  have hh := mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg z.im_pos.le r)
  have he : -2 * Real.pi * z.im / N = -(2 * Real.pi / N) * z.im := by ring
  simpa only [Real.norm_eq_abs, abs_norm, abs_of_pos (Real.exp_pos _), mul_left_comm,
    Function.comp_apply, he] using hh

end

end Erdos287.HolomorphicPoincare
