module

public import Erdos287.MaassPoincare.FundamentalUnfolding
public import Erdos287.MaassPoincare.CompactSeed
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

/-- The actual effective congruence quotient of the upper half-plane. -/
abbrev CongruenceSurface (N : ℕ) := Quotient (MulAction.orbitRel (effectiveGamma0 N) UpperHalfPlane)

def surfaceProjection (N : ℕ) : UpperHalfPlane → CongruenceSurface N := Quotient.mk _

/-- Hyperbolic area on the actual congruence quotient, induced from the proved matrix fundamental
 domain. Its `QuotientMeasureEqMeasurePreimage` instance identifies all fundamental-domain choices. -/
def quotientArea (N : ℕ) : Measure (CongruenceSurface N) :=
  (volume.restrict (congruenceDomain N)).map (surfaceProjection N)

instance (N : ℕ) : QuotientMeasureEqMeasurePreimage (volume : Measure UpperHalfPlane) (quotientArea N) :=
  (isFundamentalDomain_congruenceDomain N).quotientMeasureEqMeasurePreimage_quotientMeasure

/-- The genuine Poincaré function on the actual orbit quotient. -/
def seriesOnSurface (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) : CongruenceSurface N → ℂ :=
  Quotient.lift (series N n φ) (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    rw [← hg]
    exact invariant_effective_of_gamma (series_invariant n φ) g y)

@[simp] lemma seriesOnSurface_projection (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seriesOnSurface N n φ (surfaceProjection N z) = series N n φ z := rfl

lemma measurable_seriesOnSurface {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) :
    Measurable (seriesOnSurface N n φ) := by
  apply measurable_from_quotient.mpr
  exact (series_continuous hN n hφ hb hcut).measurable

/-- Square integrability on the proved actual congruence fundamental domain. -/
lemma integrableOn_norm_series_sq {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => ‖series N n φ z‖ ^ 2) (congruenceDomain N) := by
  have hP := series_continuous hN n hφ hb (fun y hy => (hcut y hy).1)
  have hconj : Continuous (fun z => conj (series N n φ z)) := Complex.continuous_conj.comp hP
  have hinv : ∀ (g : CongruenceSubgroup.Gamma0 N) z,
      conj (series N n φ (g.val • z)) = conj (series N n φ z) :=
    fun g z => congrArg conj (series_invariant n φ g z)
  have hh := (integrable_and_unfold_series_mul hN n hφ hb hcut hconj hinv).1.norm
  change Integrable (fun z => ‖series N n φ z‖ ^ 2) (volume.restrict (congruenceDomain N))
  simpa only [norm_mul, Complex.norm_conj, ← pow_two] using hh

lemma memLp_series_fundamentalDomain {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    MemLp (series N n φ) 2 (volume.restrict (congruenceDomain N)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (series_continuous hN n hφ hb (fun y hy => (hcut y hy).1)).aestronglyMeasurable).mpr
  exact integrableOn_norm_series_sq hN n hφ hb hcut

/-- The true Poincaré function belongs to `L²` of the actual `Γ₀(N)` orbit surface and hyperbolic area. -/
lemma memLp_seriesOnSurface {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    MemLp (seriesOnSurface N n φ) 2 (quotientArea N) := by
  have hm := measurable_seriesOnSurface hN n hφ hb (fun y hy => (hcut y hy).1)
  apply (memLp_map_measure_iff hm.aestronglyMeasurable measurable_quotient_mk''.aemeasurable).mpr
  exact memLp_series_fundamentalDomain hN n hφ hb hcut

/-- The actual Hilbert-space element used for spectral expansion. -/
def poincareL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Lp ℂ 2 (quotientArea N) :=
  (memLp_seriesOnSurface hN n hφ hb hcut).toLp (seriesOnSurface N n φ)

/-- The concrete smooth compact seed produces a true `L²` vector on every positive-level surface. -/
def compactPoincareL2 {N : ℕ} (hN : 0 < N) (n : ℤ) : Lp ℂ 2 (quotientArea N) :=
  poincareL2 hN n compactSeed_continuous (by norm_num : (0 : ℝ) < 3 / 2)
    (fun _ hy => compactSeed_support hy)

end

end Erdos287.MaassPoincare
