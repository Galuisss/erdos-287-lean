module

public import Erdos287.MaassPoincare.FundamentalDomainDensity
public import Erdos287.MaassPoincare.SmoothDomain

@[expose] public section

namespace Erdos287.MaassPoincare

open Set
open scoped ContDiff Topology MatrixGroups

noncomputable section

/-- Periodization by the actual integral translations stabilizing cusp infinity. -/
def horizontalPeriodization (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' k : ℤ, f ((k : ℝ) +ᵥ z)

lemma locallyFinite_horizontal_support (f : UpperHalfPlane → ℂ) {A : ℝ}
    (hcut : ∀ z, f z ≠ 0 → |z.re| ≤ A) :
    LocallyFinite (fun k : ℤ => Function.support (fun z => f ((k : ℝ) +ᵥ z))) := by
  intro z
  let V : Set UpperHalfPlane := {w | |w.re - z.re| < 1}
  have hV : V ∈ 𝓝 z := by
    apply (isOpen_lt ((UpperHalfPlane.continuous_re.sub continuous_const).abs) continuous_const).mem_nhds
    simp
  refine ⟨V, hV, ?_⟩
  apply (Set.finite_Icc (-⌈A + |z.re| + 1⌉) ⌈A + |z.re| + 1⌉).subset
  rintro k ⟨w, hw, hwV⟩
  have hf := hcut ((k : ℝ) +ᵥ w) hw
  rw [UpperHalfPlane.vadd_re] at hf
  have hx : |w.re| ≤ |w.re - z.re| + |z.re| := by
    have hh := abs_add_le (w.re - z.re) z.re
    simpa only [sub_add_cancel] using hh
  have hk : |(k : ℝ)| ≤ A + |z.re| + 1 := by
    have hh := abs_sub ((k : ℝ) + w.re) w.re
    have he : (k : ℝ) + w.re - w.re = (k : ℝ) := by ring
    rw [he] at hh
    change |w.re - z.re| < 1 at hwV
    linarith
  have hb := Int.le_ceil (A + |z.re| + 1)
  have hku : (k : ℝ) ≤ (⌈A + |z.re| + 1⌉ : ℤ) := (le_abs_self _).trans (hk.trans hb)
  have hkl : -((⌈A + |z.re| + 1⌉ : ℤ) : ℝ) ≤ (k : ℝ) := by
    have hlow := (neg_abs_le (k : ℝ)).trans' (neg_le_neg (hk.trans hb))
    exact hlow
  exact ⟨by exact_mod_cast hkl, by exact_mod_cast hku⟩

lemma horizontal_terms_hasFiniteSupport (f : UpperHalfPlane → ℂ) {A : ℝ}
    (hcut : ∀ z, f z ≠ 0 → |z.re| ≤ A) (z : UpperHalfPlane) :
    (fun k : ℤ => f ((k : ℝ) +ᵥ z)).HasFiniteSupport :=
  (locallyFinite_horizontal_support f hcut).point_finite z

lemma horizontalPeriodization_translate (f : UpperHalfPlane → ℂ) (k : ℤ) (z : UpperHalfPlane) :
    horizontalPeriodization f ((k : ℝ) +ᵥ z) = horizontalPeriodization f z := by
  unfold horizontalPeriodization
  have he := (Equiv.addRight k).tsum_eq (fun j : ℤ => f ((j : ℝ) +ᵥ z))
  convert he using 1
  congr 1
  funext j
  simp only [Equiv.coe_addRight, Int.cast_add, add_vadd]

lemma horizontalPeriodization_continuous {f : UpperHalfPlane → ℂ} (hf : Continuous f)
    {A : ℝ} (hcut : ∀ z, f z ≠ 0 → |z.re| ≤ A) : Continuous (horizontalPeriodization f) := by
  have he : horizontalPeriodization f = fun z => ∑ᶠ k : ℤ, f ((k : ℝ) +ᵥ z) := by
    funext z
    exact tsum_eq_finsum (horizontal_terms_hasFiniteSupport f hcut z)
  rw [he]
  apply continuous_finsum _ (locallyFinite_horizontal_support f hcut)
  intro k
  have he : (fun z : UpperHalfPlane => (k : ℝ) +ᵥ z) = fun z => (ModularGroup.T ^ k) • z := by
    funext z
    exact (UpperHalfPlane.modular_T_zpow_smul z k).symm
  change Continuous (f ∘ (fun z : UpperHalfPlane => (k : ℝ) +ᵥ z))
  rw [he]
  change Continuous (fun z : UpperHalfPlane => f (((ModularGroup.T ^ k : SL(2, ℤ)) : GL (Fin 2) ℝ) • z))
  exact hf.comp (continuous_const_smul _)

lemma horizontalPeriodization_height_support (f : UpperHalfPlane → ℂ) {b B : ℝ}
    (hcut : ∀ z, f z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) {z : UpperHalfPlane}
    (hz : horizontalPeriodization f z ≠ 0) : b ≤ z.im ∧ z.im ≤ B := by
  by_contra hn
  apply hz
  have hterms (k : ℤ) : f ((k : ℝ) +ᵥ z) = 0 := by
    by_contra hk
    have hh := hcut ((k : ℝ) +ᵥ z) hk
    rw [UpperHalfPlane.vadd_im] at hh
    exact hn hh
  simp only [horizontalPeriodization, hterms, tsum_zero]

lemma CoordinateSmooth.mobius {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f) (g : SL(2, ℤ)) :
    CoordinateSmooth (fun z => f (g • z)) := by
  intro z
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (g : GL (Fin 2) ℝ).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)
  have hg : (0 : ℝ) < (g : GL (Fin 2) ℝ).val.det := by rw [hdet]; norm_num
  have hG : ContDiffAt ℝ ∞ G (z : ℂ) := (UpperHalfPlane.analyticAt_smul hg z).contDiffAt.restrict_scalars ℝ
  have hF : ContDiffAt ℝ ∞ F (G (z : ℂ)) := by
    simpa only [G, UpperHalfPlane.ofComplex_apply] using hf (g • z)
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [F, G, Function.comp_def, UpperHalfPlane.ofComplex_apply]
  rw [he]
  exact hF.comp _ hG

lemma horizontalPeriodization_coordinateSmooth {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f)
    {A : ℝ} (hcut : ∀ z, f z ≠ 0 → |z.re| ≤ A) : CoordinateSmooth (horizontalPeriodization f) := by
  classical
  intro z
  obtain ⟨s, hs⟩ := (locallyFinite_horizontal_support f hcut).exists_finset_support z
  have he : horizontalPeriodization f =ᶠ[𝓝 z] (fun w => ∑ k ∈ s, f ((k : ℝ) +ᵥ w)) := by
    filter_upwards [hs] with w hw
    apply tsum_eq_sum
    intro k hk
    by_contra hn
    exact hk (hw hn)
  have hc : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    have hh := (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) z.im_pos).continuousAt
    change Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
      (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) at hh
    simpa only [UpperHalfPlane.ofComplex_apply] using hh
  apply (ContDiffAt.sum (s := s) (fun k _ => ?_)).congr_of_eventuallyEq (he.comp_tendsto hc)
  have hh := hf.mobius (ModularGroup.T ^ k) z
  simpa only [UpperHalfPlane.modular_T_zpow_smul] using hh

end

end Erdos287.MaassPoincare
