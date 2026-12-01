module

public import Erdos287.MaassPoincare.StripFourierDensity.Cylinder
public import Erdos287.PoincareBound.Synthesis

@[expose] public section

namespace Erdos287.MaassPoincare.StripFourierDensity

open Set MeasureTheory Finset
open scoped ContDiff

noncomputable section

lemma fourier_eq_phase (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (1 : ℝ)) = phase n x := by
  rw [fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  ring

/-- The true upper-half-plane point represented by a cylinder coordinate. -/
def cylinderPoint {b B : ℝ} (hb : 0 < b) (p : ℝ × Icc b B) : UpperHalfPlane :=
  ⟨⟨p.1, p.2.val⟩, hb.trans_le p.2.property.1⟩

lemma cylinderPoint_continuous {b B : ℝ} (hb : 0 < b) : Continuous (cylinderPoint (B := B) hb) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p : ℝ × Icc b B => Complex.mk p.1 p.2.val)
  have hh : Continuous (fun p : ℝ × Icc b B =>
      (p.1 : ℂ) + (p.2.val : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
        continuous_const)
  convert hh using 1
  funext p
  apply Complex.ext <;> simp

/-- A periodic function on the genuine positive-height slab as a continuous cylinder function. -/
def cylinderFunction {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) : C(Cylinder b B, ℂ) := by
  let G : C(ℝ × Icc b B, ℂ) := ⟨F ∘ cylinderPoint hb, hF.comp (cylinderPoint_continuous hb)⟩
  have hG : G.curry 0 = G.curry 1 := by
    ext y
    change F (cylinderPoint hb (0, y)) = F (cylinderPoint hb (1, y))
    have he : cylinderPoint hb (1, y) = (1 : ℝ) +ᵥ cylinderPoint hb (0, y) := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [cylinderPoint, UpperHalfPlane.coe_vadd]
    rw [he]
    simpa only [Int.cast_one] using (hper 1 (cylinderPoint hb (0, y))).symm
  exact (⟨AddCircle.liftIco (1 : ℝ) 0 G.curry,
    AddCircle.liftIco_zero_continuous hG G.curry.continuous.continuousOn⟩ :
    C(AddCircle (1 : ℝ), C(Icc b B, ℂ))).uncurry

lemma cylinderFunction_apply {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) {z : UpperHalfPlane}
    (hx : z.re ∈ Ico (0 : ℝ) 1) (hy : z.im ∈ Icc b B) :
    cylinderFunction hF hper hb ((z.re : AddCircle (1 : ℝ)), ⟨z.im, hy⟩) = F z := by
  change (AddCircle.liftIco (1 : ℝ) 0
    (⟨F ∘ cylinderPoint hb, hF.comp (cylinderPoint_continuous hb)⟩ :
      C(ℝ × Icc b B, ℂ)).curry (z.re : AddCircle (1 : ℝ))) ⟨z.im, hy⟩ = _
  rw [AddCircle.liftIco_zero_coe_apply hx]
  congr 1

/-- Group the finitely many height monomials by their actual integer Fourier frequency. -/
def heightPolynomial (a : (ℤ × ℕ) →₀ ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  ∑ p ∈ a.support.filter (fun p => p.1 = n), a p * (y : ℂ) ^ p.2

lemma heightPolynomial_contDiff (a : (ℤ × ℕ) →₀ ℂ) (n : ℤ) :
    ContDiff ℝ ∞ (heightPolynomial a n) := by
  apply ContDiff.sum
  intro p hp
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.pow p.2)

lemma grouped_seedCombination (a : (ℤ × ℕ) →₀ ℂ) (χ : ℝ → ℂ) (z : UpperHalfPlane) :
    PoincareBound.seedCombination (a.support.image Prod.fst) (fun _ => 1)
      (fun n y => χ y * heightPolynomial a n y) z =
      χ z.im * ∑ p ∈ a.support, a p * phase p.1 z.re * (z.im : ℂ) ^ p.2 := by
  classical
  unfold PoincareBound.seedCombination
  simp only [one_mul]
  change (∑ n ∈ a.support.image Prod.fst,
    (χ z.im * heightPolynomial a n z.im) * phase n z.re) = _
  calc
    _ = ∑ n ∈ a.support.image Prod.fst, ∑ p ∈ a.support with p.1 = n,
        χ z.im * (a p * phase p.1 z.re * (z.im : ℂ) ^ p.2) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [heightPolynomial, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      rw [he]
      ring
    _ = ∑ p ∈ a.support, χ z.im * (a p * phase p.1 z.re * (z.im : ℂ) ^ p.2) :=
      Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Prod.fst hp) _
    _ = _ := by rw [Finset.mul_sum]

lemma polynomial_sum_apply (a : (ℤ × ℕ) →₀ ℂ) {b B : ℝ} (z : UpperHalfPlane)
    (hy : z.im ∈ Icc b B) :
    (a.sum (fun p c => c • monomial b B p))
      ((z.re : AddCircle (1 : ℝ)), ⟨z.im, hy⟩) =
      ∑ p ∈ a.support, a p * phase p.1 z.re * (z.im : ℂ) ^ p.2 := by
  simp only [Finsupp.sum, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    monomial, ContinuousMap.coe_mk, smul_eq_mul, fourier_eq_phase, mul_assoc]

/-- A fixed smooth height cutoff turns uniform cylinder approximation into genuine finite seeds. -/
lemma exists_uniform_seedCombination {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hχnorm : ∀ y, ‖χ y‖ ≤ 1)
    (hχcut : ∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hχone : ∀ z, F z ≠ 0 → χ z.im = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (φ : ℤ → ℝ → ℂ),
      (∀ n ∈ I, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) ∧
      (∀ z, PoincareBound.seedCombination I (fun _ => 1) φ z ≠ 0 →
        b ≤ z.im ∧ z.im ≤ B) ∧
      (∀ z ∈ standardStrip, ‖F z - PoincareBound.seedCombination I (fun _ => 1) φ z‖ ≤ ε) := by
  classical
  obtain ⟨a, ha⟩ := exists_uniform_polynomial b B (cylinderFunction hF hper hb) hε
  refine ⟨a.support.image Prod.fst, fun n y => χ y * heightPolynomial a n y,
    fun n _ => hχ.mul (heightPolynomial_contDiff a n), ?_, ?_, ?_⟩
  · intro n hn y hy
    apply hχcut y
    intro hzero
    exact hy (by simp [hzero])
  · apply PoincareBound.seedCombination_heightSupport
    intro n hn y hy
    apply hχcut y
    intro hzero
    exact hy (by simp [hzero])
  · intro z hz
    by_cases hy : z.im ∈ Icc b B
    · have hFn : F z = χ z.im * F z := by
        by_cases hFz : F z = 0
        · simp [hFz]
        · rw [hχone z hFz, one_mul]
      rw [grouped_seedCombination, hFn, ← mul_sub]
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (hχnorm z.im) (norm_nonneg _)).trans
      rw [one_mul]
      have hp := (cylinderFunction hF hper hb -
        a.sum (fun p c => c • monomial b B p)).norm_coe_le_norm
          ((z.re : AddCircle (1 : ℝ)), ⟨z.im, hy⟩)
      have he := polynomial_sum_apply a z hy
      have hf := cylinderFunction_apply hF hper hb hz hy
      simpa only [ContinuousMap.sub_apply, he, hf] using hp.trans ha.le
    · have hFz : F z = 0 := by
        by_contra hn
        have hc := hχcut z.im (by rw [hχone z hn]; exact one_ne_zero)
        exact hy hc
      have hχz : χ z.im = 0 := by
        by_contra hn
        exact hy (hχcut z.im hn)
      rw [grouped_seedCombination, hFz, hχz, zero_mul, sub_self, norm_zero]
      exact hε.le

end

end Erdos287.MaassPoincare.StripFourierDensity
