module

public import Erdos287.MaassPoincare.CuspTransport.Poincare
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped ContDiff MatrixGroups Topology

noncomputable section

/-- A genuine nonzero compact-height Poincaré value has an actual congruence image in the compact
closed width-one height rectangle. -/
lemma series_nonzero_has_heightBox_image {N : ℕ} (n : ℤ) {φ : ℝ → ℂ} {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {z : UpperHalfPlane} (hz : series N n φ z ≠ 0) :
    ∃ γ : CongruenceSubgroup.Gamma0 N, γ.val • z ∈ heightBox b B := by
  have hex : ∃ q : CuspCoset N, term n φ q z ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hz
    change (∑' q : CuspCoset N, term n φ q z) = 0
    simp only [hh, tsum_zero]
  obtain ⟨q, hq⟩ := hex
  rw [term_representative n φ q z] at hq
  let t := (representative q).val • z
  have ht : b ≤ t.im ∧ t.im ≤ B := hcut _ (left_ne_zero_of_mul hq)
  let k : ℤ := -⌊t.re⌋
  let γ : CongruenceSubgroup.Gamma0 N := translation N k * representative q
  have hγ : γ.val • z = (k : ℝ) +ᵥ t := by
    change ((translation N k).val * (representative q).val) • z = _
    rw [mul_smul]
    exact UpperHalfPlane.modular_T_zpow_smul t k
  refine ⟨γ, ?_⟩
  rw [hγ]
  change ((k : ℝ) +ᵥ t).re ∈ Icc (0 : ℝ) 1 ∧ ((k : ℝ) +ᵥ t).im ∈ Icc b B
  rw [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
  refine ⟨⟨?_, ?_⟩, ht⟩
  · dsimp only [k]
    rw [Int.cast_neg]
    linarith [Int.floor_le t.re]
  · dsimp only [k]
    rw [Int.cast_neg]
    linarith [Int.lt_floor_add_one t.re]

/-- A fixed compact positive-height slab of actual congruence images covers every nonzero point
of a genuinely transported compact-height Poincaré function. -/
lemma exists_transported_height_slab {u v : ℕ} (w : Data u v) (hu : 0 < u)
    (n : ℤ) {φ : ℝ → ℂ} {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ a A : ℝ, 0 < a ∧ ∀ z : UpperHalfPlane, series (u * v) n φ (w.element hu • z) ≠ 0 →
      ∃ δ : CongruenceSubgroup.Gamma0 (u * v), a ≤ (δ.val • z).im ∧ (δ.val • z).im ≤ A := by
  let K : Set UpperHalfPlane := (fun z => (w.element hu)⁻¹ • z) '' heightBox b (max B b)
  have hK : IsCompact K := by
    apply (isCompact_heightBox hb (max B b)).image
    simpa only [Data.element_inverse] using! (w.inverse.isometry hu).continuous
  let z₀ : UpperHalfPlane := ⟨⟨0, b⟩, hb⟩
  have hz₀ : z₀ ∈ heightBox b (max B b) := ⟨⟨le_rfl, by norm_num [z₀]⟩, le_rfl, le_max_right _ _⟩
  have hKne : K.Nonempty := ⟨(w.element hu)⁻¹ • z₀, z₀, hz₀, rfl⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hKne UpperHalfPlane.continuous_im.continuousOn
  refine ⟨p.im, q.im, p.im_pos, ?_⟩
  intro z hz
  obtain ⟨γ, hγ⟩ := series_nonzero_has_heightBox_image n hcut hz
  obtain ⟨δ, hδ, hconj⟩ := w.inverse.conjugate_exists hu γ.val γ.property
  rw [Data.element_inverse, inv_inv] at hconj
  have hact : δ • z = (w.element hu)⁻¹ • (γ.val • (w.element hu • z)) := by
    rw [← CuspNormalizer.realEmbedding_smul δ, ← hconj]
    simp only [mul_smul, CuspNormalizer.realEmbedding_smul]
  have hδK : δ • z ∈ K := by
    refine ⟨γ.val • (w.element hu • z), ⟨hγ.1, hγ.2.1, hγ.2.2.trans (le_max_left _ _)⟩, hact.symm⟩
  exact ⟨⟨δ, hδ⟩, hmin hδK, hmax hδK⟩

/-- A genuine nonnegative real smooth height cutoff, fixed before any Fourier approximation. -/
lemma exists_real_height_cutoff {a A : ℝ} (ha : 0 < a) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y) ∧
      (∀ y, χ y ≠ 0 → a / 4 ≤ y ∧ y ≤ 2 * max A a) ∧
      (∀ y, a ≤ y → y ≤ A → χ y = 1) := by
  let C := max A a
  have haC : a ≤ C := le_max_right _ _
  let χ : ContDiffBump C :=
    { rIn := C - a / 2
      rOut := C - a / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨χ, χ.contDiff, fun y => χ.nonneg, ?_, ?_⟩
  · intro y hy
    have hh : |y - C| < C - a / 4 := by
      have hh : y ∈ Function.support χ := hy
      rw [χ.support_eq] at hh
      simpa only [Metric.mem_ball, Real.dist_eq, χ] using hh
    have hh' := abs_lt.mp hh
    constructor <;> linarith
  · intro y hya hyA
    have hyC : y ≤ C := hyA.trans (le_max_left _ _)
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(C - a / 2) ≤ y - C ∧ y - C ≤ C - a / 2
    constructor <;> linarith

lemma zeroMode_term_real {N : ℕ} (χ : ℝ → ℝ) (q : CuspCoset N) (z : UpperHalfPlane) :
    term 0 (fun y => (χ y : ℂ)) q z = (χ (height q z) : ℂ) := by
  induction q using Quotient.inductionOn with | h γ =>
    change seed 0 (fun y => (χ y : ℂ)) (γ.val • z) = (χ (height (mkCoset γ) z) : ℂ)
    rw [height_mk]
    simp only [seed, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]

lemma zeroMode_series_re_ge {N : ℕ} (hN : 0 < N) {χ : ℝ → ℝ}
    (hχ : ∀ y, 0 ≤ χ y) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, χ y ≠ 0 → b ≤ y)
    (z : UpperHalfPlane) : χ z.im ≤ (series N 0 (fun y => (χ y : ℂ)) z).re := by
  have hccut : ∀ y, (χ y : ℂ) ≠ 0 → b ≤ y := fun y hy => hcut y (Complex.ofReal_ne_zero.mp hy)
  have hs := summable_term hN 0 (fun y => (χ y : ℂ)) hb hccut z
  have he : (series N 0 (fun y => (χ y : ℂ)) z).re = ∑' q : CuspCoset N, χ (height q z) := by
    change (Complex.reCLM : ℂ →L[ℝ] ℝ) (∑' q : CuspCoset N, term 0 (fun y => (χ y : ℂ)) q z) = _
    rw [ContinuousLinearMap.map_tsum _ hs]
    apply tsum_congr
    intro q
    rw [zeroMode_term_real]
    exact Complex.ofReal_re _
  have hfin : (fun q : CuspCoset N => χ (height q z)).HasFiniteSupport := by
    apply (finite_height_ge hN z hb).subset
    intro q hq
    exact hcut _ hq
  have hsr : Summable (fun q : CuspCoset N => χ (height q z)) := summable_of_hasFiniteSupport hfin
  have hh := hsr.le_tsum (mkCoset (1 : CongruenceSubgroup.Gamma0 N))
    (fun _ _ => hχ _)
  rw [he]
  simpa only [height_mk, Subgroup.coe_one, one_smul] using hh

/-- A fixed genuine nonnegative smooth zero-mode Poincaré denominator is at least one wherever
the transported Poincaré function is nonzero. -/
lemma exists_periodic_denominator {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)
    (n : ℤ) {φ : ℝ → ℂ} {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ (χ : ℝ → ℝ) (a A : ℝ), ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y) ∧ 0 < a ∧
      (∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A) ∧
      ∀ z, series (u * v) n φ (w.element hu • z) ≠ 0 →
        1 ≤ (series (u * v) 0 (fun y => (χ y : ℂ)) z).re := by
  obtain ⟨a, A, ha, hcover⟩ := exists_transported_height_slab w hu n hb hcut
  obtain ⟨χ, hχ, hχpos, hχcut, hχone⟩ := exists_real_height_cutoff (A := A) ha
  refine ⟨χ, a / 4, 2 * max A a, hχ, hχpos, by positivity, hχcut, ?_⟩
  intro z hz
  obtain ⟨δ, hδ⟩ := hcover z hz
  have hh := zeroMode_series_re_ge (Nat.mul_pos hu hv) hχpos
    (by positivity : 0 < a / 4) (fun y hy => (hχcut y hy).1) (δ.val • z)
  rw [hχone _ hδ.1 hδ.2, series_invariant] at hh
  exact hh

end

end Erdos287.MaassPoincare.CuspTransport
