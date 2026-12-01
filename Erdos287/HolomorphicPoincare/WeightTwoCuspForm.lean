import Erdos287.HolomorphicPoincare.EndpointGrowth
import Erdos287.HolomorphicPoincare.SubquadraticCusp

/-! Genuine native weight-two Poincaré cusp forms, with every rational cusp condition paid. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set
open scoped MatrixGroups ModularForm Topology

def weightTwoPrincipalTranslatedForm {N n : ℕ} (hn : 0 < n) (a : SL(2, ℤ)) :
    SlashInvariantForm (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun := weightTwoFunction N n ∣[(2 : ℤ)] a
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    have hconj := (CongruenceSubgroup.Gamma_normal N).conj_mem g hg a
    have hlevel : a * g * a⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
      (CongruenceSubgroup.Gamma_mem.mp hconj).2.2.1
    have he : a * g = (a * g * a⁻¹) * a := by group
    change (weightTwoFunction N n ∣[(2 : ℤ)] a) ∣[(2 : ℤ)] g = _
    rw [← SlashAction.slash_mul, he, SlashAction.slash_mul]
    exact congrArg (fun f => f ∣[(2 : ℤ)] a)
      (weightTwoFunction_slash_invariant hn ⟨a * g * a⁻¹, hlevel⟩)

lemma weightTwo_slash_tendsto_verticalStrip {N n : ℕ} (hn : 0 < n)
    (a : SL(2, ℤ)) (hc : a 1 0 ≠ 0) {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (weightTwoFunction N n ∣[(2 : ℤ)] a)
      (atImInfty ⊓ 𝓟 (verticalStrip A 1)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (show Tendsto (fun z : UpperHalfPlane => z.im) atImInfty atTop from tendsto_comap)
  have hb := ht.const_mul (weightTwoGrowthConstant n * cuspDenominatorConstant a A ^ (7 / 4 : ℝ))
  simp only [mul_zero] at hb
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _
    (hb.mono_left inf_le_left)
  apply Filter.mem_inf_of_right
  rw [Filter.mem_principal]
  intro z hz
  simpa only [Function.comp_apply, neg_div, Set.mem_setOf_eq] using
    subquadratic_slash_bound (weightTwoGrowthConstant_nonneg n)
      (norm_weightTwoFunction_le_subquadratic (N := N) hn) a hc hA z hz.1 hz.2

/-- The actual Gaussian endpoint vanishes at every rational cusp. -/
theorem weightTwo_slash_isZeroAtImInfty {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (a : SL(2, ℤ)) : IsZeroAtImInfty (weightTwoFunction N n ∣[(2 : ℤ)] a) := by
  by_cases hc : a 1 0 = 0
  · exact (weightTwoFunction_isZeroAtImInfty hn).slash _
      (by change ((a 1 0 : ℤ) : ℝ) = 0; exact_mod_cast hc)
  have hh := weightTwo_slash_tendsto_verticalStrip (N := N) hn a hc (Nat.cast_nonneg N)
  rw [Metric.tendsto_nhds] at hh
  rw [IsZeroAtImInfty, ZeroAtFilter, Metric.tendsto_nhds]
  intro ε hε
  have hev := eventually_inf_principal.mp (hh ε hε)
  obtain ⟨B, hB⟩ := (atImInfty_mem _).mp hev
  apply (atImInfty_mem _).mpr
  refine ⟨max B 1, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := ModularGroup_T_zpow_mem_verticalStrip z hN
  have him : (ModularGroup.T ^ ((N : ℤ) * m) • z).im = z.im := by
    rw [modular_T_zpow_smul, vadd_im]
  have hBm : B ≤ (ModularGroup.T ^ ((N : ℤ) * m) • z).im := by
    rw [him]
    exact (le_max_left B 1).trans hz
  have hmem : ModularGroup.T ^ ((N : ℤ) * m) • z ∈ verticalStrip (N : ℝ) 1 :=
    ⟨hm.1, by rw [him]; exact (le_max_right B 1).trans hz⟩
  have hvalue := hB _ hBm hmem
  have hperiod := SlashInvariantForm.T_zpow_width_invariant N (2 : ℤ) m
    (weightTwoPrincipalTranslatedForm (N := N) hn a) z
  change (weightTwoFunction N n ∣[(2 : ℤ)] a)
    (ModularGroup.T ^ ((N : ℤ) * m) • z) = _ at hperiod
  rwa [hperiod] at hvalue

/-- Native `Γ₀(N)` weight-two Poincaré cusp form from the genuine regularized cusp-coset series. -/
def weightTwoCuspForm {N n : ℕ} [NeZero N] (hn : 0 < n) : HolomorphicSieve.Forms N 2 where
  __ := weightTwoSlashInvariantForm hn
  holo' := weightTwoFunction_mdifferentiable hn
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    exact fun a _ => weightTwo_slash_isZeroAtImInfty (NeZero.pos N) hn a

@[simp] lemma weightTwoCuspForm_apply {N n : ℕ} [NeZero N] (hn : 0 < n)
    (z : UpperHalfPlane) : weightTwoCuspForm (N := N) hn z = weightTwoFunction N n z := rfl

/-- Exact native positive-frequency `J₁` trace formula, including the endpoint weight two. -/
theorem qCoefficient_weightTwoCuspForm {N n : ℕ} [NeZero N] (hn : 0 < n) (m : ℕ) :
    HolomorphicSieve.qCoefficient (weightTwoCuspForm (N := N) hn) m =
      weightTwoCoefficient N n m := qExpansion_endpoint_coeff hn m

end

end Erdos287.HolomorphicPoincare
