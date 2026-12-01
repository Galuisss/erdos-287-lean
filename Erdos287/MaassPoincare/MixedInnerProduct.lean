module

public import Erdos287.MaassPoincare.MixedGeometricExpansion
public import Erdos287.MaassPoincare.CuspTransport.Unitary
public import Erdos287.MaassPoincare.HeightPairing

/-! True mixed-cusp quotient inner products unfold to their actual translated Fourier pairing. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer MeasureTheory
open scoped MatrixGroups ComplexConjugate InnerProductSpace

set_option backward.isDefEq.respectTransparency false

variable {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)

lemma series_normalized_invariant (n : ℤ) (φ : ℝ → ℂ)
    (g : CongruenceSubgroup.Gamma0 (u * v)) (z : UpperHalfPlane) :
    series (u * v) n φ (w.element hu • (g.val • z)) = series (u * v) n φ (w.element hu • z) := by
  obtain ⟨δ, hδ, he⟩ := w.conjugate_exists hu g.val g.property
  have hmul : w.element hu * realEmbedding g.val = realEmbedding δ * w.element hu := by
    have hh := congrArg (fun A => A * w.element hu) he
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  rw [← realEmbedding_smul, ← mul_smul, hmul, mul_smul, realEmbedding_smul]
  exact series_invariant n φ ⟨δ, hδ⟩ _

include hv

lemma surface_pairing_normalized_unfold (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    (∫ q : CongruenceSurface (u * v), seriesOnSurface (u * v) n φ q *
      conj (seriesOnSurface (u * v) m ψ (CuspTransport.surfaceEquiv w hu q)) ∂quotientArea (u * v)) =
      ∫ z in standardStrip, seed n φ z * conj (series (u * v) m ψ (w.element hu • z)) := by
  have hP := measurable_seriesOnSurface (Nat.mul_pos hu hv) n hφ hb (fun y hy => (hφcut y hy).1)
  have hQ := measurable_seriesOnSurface (Nat.mul_pos hu hv) m hψ hc (fun y hy => (hψcut y hy).1)
  have hm : Measurable (fun q : CongruenceSurface (u * v) => seriesOnSurface (u * v) n φ q *
      conj (seriesOnSurface (u * v) m ψ (CuspTransport.surfaceEquiv w hu q))) :=
    hP.mul (Complex.continuous_conj.measurable.comp (hQ.comp (CuspTransport.surfaceEquiv w hu).measurable))
  have hπ : Measurable (surfaceProjection (u * v)) := measurable_quotient_mk''
  calc
    _ = ∫ z in congruenceDomain (u * v), series (u * v) n φ z *
        conj (series (u * v) m ψ (w.element hu • z)) := by
      rw [quotientArea, integral_map hπ.aemeasurable hm.aestronglyMeasurable]
      apply setIntegral_congr_fun (isOpen_congruenceDomain (u * v)).measurableSet
      intro z hz
      dsimp only
      rw [CuspTransport.surfaceEquiv_projection, seriesOnSurface_projection, seriesOnSurface_projection]
    _ = _ := by
      have hcont : Continuous (fun z => conj (series (u * v) m ψ (w.element hu • z))) :=
        Complex.continuous_conj.comp ((series_continuous (Nat.mul_pos hu hv) m hψ hc
          (fun y hy => (hψcut y hy).1)).comp (continuous_const_smul _))
      exact (integrable_and_unfold_series_mul (Nat.mul_pos hu hv) n hφ hb hφcut hcont
        (fun g z => congrArg conj (series_normalized_invariant w hu m ψ g z))).2

lemma poincareL2_inner_normalized_unfold (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (CuspTransport.unitary w hu (poincareL2 (Nat.mul_pos hu hv) m hψ hc hψcut))
      (poincareL2 (Nat.mul_pos hu hv) n hφ hb hφcut) =
      ∫ z in standardStrip, seed n φ z * conj (series (u * v) m ψ (w.element hu • z)) := by
  rw [L2.inner_def]
  apply Eq.trans _ (surface_pairing_normalized_unfold w hu hv n m hφ hψ hb hc hφcut hψcut)
  apply integral_congr_ae
  have hP := (memLp_seriesOnSurface (Nat.mul_pos hu hv) n hφ hb hφcut).coeFn_toLp
  have hQ := CuspTransport.unitary_rep_ae w hu (memLp_seriesOnSurface (Nat.mul_pos hu hv) m hψ hc hψcut)
  filter_upwards [hP, hQ] with q hp hq
  change (poincareL2 (Nat.mul_pos hu hv) n hφ hb hφcut) q = seriesOnSurface (u * v) n φ q at hp
  change (CuspTransport.unitary w hu (poincareL2 (Nat.mul_pos hu hv) m hψ hc hψcut)) q =
    seriesOnSurface (u * v) m ψ (CuspTransport.surfaceEquiv w hu q) at hq
  rw [RCLike.inner_apply, hp, hq]

lemma poincareL2_inner_normalized_height (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (CuspTransport.unitary w hu (poincareL2 (Nat.mul_pos hu hv) m hψ hc hψcut))
      (poincareL2 (Nat.mul_pos hu hv) n hφ hb hφcut) =
      ∫ y in Set.Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (fun z => series (u * v) m ψ (w.element hu • z)) n y)) := by
  rw [poincareL2_inner_normalized_unfold w hu hv n m hφ hψ hb hc hφcut hψcut]
  exact integral_seed_pairing_eq_height n hφ hb hφcut
    ((series_continuous (Nat.mul_pos hu hv) m hψ hc (fun y hy => (hψcut y hy).1)).comp (continuous_const_smul _))

end
end Erdos287.MaassPoincare
