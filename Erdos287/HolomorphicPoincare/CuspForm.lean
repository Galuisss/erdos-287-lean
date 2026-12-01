module

public import Erdos287.HolomorphicPoincare.CuspDecay
public import Erdos287.HolomorphicSieve.Weighted

/-! Genuine native holomorphic Poincaré cusp forms in even weight at least four. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set Matrix EisensteinSeries
open scoped MatrixGroups ModularForm Topology

lemma series_slash_eq_tsum {N : ℕ} (w n : ℕ) (a : SL(2, ℤ)) (z : UpperHalfPlane) :
    (series N w n ∣[((2 * w : ℕ) : ℤ)] a) z =
      ∑' q : CuspCoset N, (term w n q ∣[((2 * w : ℕ) : ℤ)] a) z := by
  simp only [ModularForm.SL_slash_apply, series, ← tsum_mul_right]

/-- Every integral translate is still invariant under the principal congruence subgroup. -/
def principalTranslatedForm (N w n : ℕ) (a : SL(2, ℤ)) :
    SlashInvariantForm (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) (2 * w : ℕ) where
  toFun := series N w n ∣[((2 * w : ℕ) : ℤ)] a
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    have hconj := (CongruenceSubgroup.Gamma_normal N).conj_mem g hg a
    have hlevel : a * g * a⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
      (CongruenceSubgroup.Gamma_mem.mp hconj).2.2.1
    have he : a * g = (a * g * a⁻¹) * a := by group
    change (series N w n ∣[((2 * w : ℕ) : ℤ)] a) ∣[((2 * w : ℕ) : ℤ)] g = _
    rw [← SlashAction.slash_mul, he, SlashAction.slash_mul]
    exact congrArg (fun f => f ∣[((2 * w : ℕ) : ℤ)] a)
      (series_slash_invariant w n ⟨a * g * a⁻¹, hlevel⟩)

lemma series_slash_tendsto_verticalStrip {N w n : ℕ} (hw : 2 ≤ w) (hn : 0 < n)
    (a : SL(2, ℤ)) (A : ℝ) :
    Tendsto (series N w n ∣[((2 * w : ℕ) : ℤ)] a)
      (atImInfty ⊓ 𝓟 (verticalStrip A 2)) (𝓝 0) := by
  let majorant : CuspCoset N → ℝ := fun q =>
    r ⟨⟨A, 2⟩, by norm_num⟩ ^ (-(2 * w : ℕ) : ℝ) *
      ‖translatedRowVector a q‖ ^ (-(2 * w : ℕ) : ℝ)
  have hk : (2 : ℝ) < (2 * w : ℕ) := by exact_mod_cast (by omega : 2 < 2 * w)
  have hsum : Summable majorant :=
    ((summable_one_div_norm_rpow hk).comp_injective
      (translatedRowVector_injective (N := N) a)).mul_left _
  have hlim (q : CuspCoset N) :
      Tendsto (fun z => (term w n q ∣[((2 * w : ℕ) : ℤ)] a) z)
        (atImInfty ⊓ 𝓟 (verticalStrip A 2)) (𝓝 (0 : ℂ)) := by
    rw [term_eq_slash_matrix, ← SlashAction.slash_mul]
    exact (slash_seed_isZeroAtImInfty (by omega) hn _).mono_left inf_le_left
  have hbound : ∀ᶠ z in atImInfty ⊓ 𝓟 (verticalStrip A 2),
      ∀ q : CuspCoset N, ‖(term w n q ∣[((2 * w : ℕ) : ℤ)] a) z‖ ≤ majorant q := by
    apply Filter.mem_inf_of_right
    rw [Filter.mem_principal]
    intro z hz q
    apply (norm_term_slash_le_eisSummand w n a q z).trans
    simpa only [majorant, eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg,
      Int.cast_natCast] using
      summand_bound_of_mem_verticalStrip (by positivity : (0 : ℝ) ≤ (2 * w : ℕ))
        (translatedRowVector a q) (by norm_num : (0 : ℝ) < 2) hz
  have hh := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  simpa only [tsum_zero, ← series_slash_eq_tsum] using hh

/-- Positive-frequency Poincaré series vanish at every rational cusp. -/
theorem series_slash_isZeroAtImInfty {N w n : ℕ} (hN : 0 < N) (hw : 2 ≤ w)
    (hn : 0 < n) (a : SL(2, ℤ)) :
    IsZeroAtImInfty (series N w n ∣[((2 * w : ℕ) : ℤ)] a) := by
  have hh := series_slash_tendsto_verticalStrip (N := N) hw hn a (N : ℝ)
  rw [Metric.tendsto_nhds] at hh
  rw [IsZeroAtImInfty, ZeroAtFilter, Metric.tendsto_nhds]
  intro ε hε
  have hev := eventually_inf_principal.mp (hh ε hε)
  obtain ⟨B, hB⟩ := (atImInfty_mem _).mp hev
  apply (atImInfty_mem _).mpr
  refine ⟨max B 2, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := ModularGroup_T_zpow_mem_verticalStrip z hN
  have him : (ModularGroup.T ^ ((N : ℤ) * m) • z).im = z.im := by
    rw [modular_T_zpow_smul, vadd_im]
  have hBm : B ≤ (ModularGroup.T ^ ((N : ℤ) * m) • z).im := by
    rw [him]
    exact (le_max_left B 2).trans hz
  have hmem : ModularGroup.T ^ ((N : ℤ) * m) • z ∈ verticalStrip (N : ℝ) 2 :=
    ⟨hm.1, by rw [him]; exact (le_max_right B 2).trans hz⟩
  have hvalue := hB _ hBm hmem
  have hperiod := SlashInvariantForm.T_zpow_width_invariant N ((2 * w : ℕ) : ℤ) m
    (principalTranslatedForm N w n a) z
  change (series N w n ∣[((2 * w : ℕ) : ℤ)] a)
    (ModularGroup.T ^ ((N : ℤ) * m) • z) = _ at hperiod
  rwa [hperiod] at hvalue

/-- The actual holomorphic Poincaré series, bundled as a native `Γ₀(N)` cusp form. -/
def cuspForm {N w n : ℕ} [NeZero N] (hw : 2 ≤ w) (hn : 0 < n) :
    HolomorphicSieve.Forms N (2 * w) where
  __ := slashInvariantForm N w n
  holo' := series_mdifferentiable hw n
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    exact fun a _ => series_slash_isZeroAtImInfty (NeZero.pos N) hw hn a

@[simp] lemma cuspForm_apply {N w n : ℕ} [NeZero N] (hw : 2 ≤ w) (hn : 0 < n)
    (z : UpperHalfPlane) : cuspForm (N := N) hw hn z = series N w n z := rfl

end

end Erdos287.HolomorphicPoincare
