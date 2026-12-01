module

public import Erdos287.MaassPoincare.CuspTransport.Smooth
public import Erdos287.MaassPoincare.Multiplicity
public import Erdos287.PoincareBound.Hilbert
public import Erdos287.SpectralProbe.LpPairing

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped ContDiff ComplexConjugate

noncomputable section

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

/-- The genuine Fourier Poincaré series in the normalized coordinates of the transported cusp. -/
def cuspSeries (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  series (u * v) n φ ((w.element hu)⁻¹ • z)

@[simp] lemma cuspSeries_surface (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    (seriesOnSurface (u * v) n φ ∘ (surfaceEquiv w hu).symm) (surfaceProjection (u * v) z) =
      cuspSeries w hu n φ z := by
  change series (u * v) n φ (w.inverse.element hu • z) = _
  rw [Data.element_inverse]
  rfl

/-- The same proved primitive-row packing constant holds in the actual normalized cusp coordinates. -/
lemma norm_cuspSeries_sq_le_height_sum (hv : 0 < v) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    ‖cuspSeries w hu n φ z‖ ^ 2 ≤
      (1 + Real.pi / (((u * v : ℕ) : ℝ) * b)) *
        ∑' q : CuspCoset (u * v), ‖φ (height q ((w.element hu)⁻¹ • z))‖ ^ 2 :=
  norm_series_sq_le_height_sum (Nat.mul_pos hu hv) n φ hb hφ _

lemma hyperbolicLaplacian_cuspSeries (hv : 0 < v) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    hyperbolicLaplacian (cuspSeries w hu n φ) z = cuspSeries w hu n (laplacianHeight n φ) z := by
  change hyperbolicLaplacian (fun t => series (u * v) n φ ((w.element hu)⁻¹ • t)) z = _
  rw [hyperbolicLaplacian_realMobius (w.element hu)⁻¹ z
    ((series_coordinate_contDiffAt (Nat.mul_pos hu hv) n hφ hb hcut
      (((w.element hu)⁻¹ • z).im_pos)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))]
  exact hyperbolicLaplacian_series_eq (Nat.mul_pos hu hv) n hφ hb hcut _

/-- Every actual cusp vector has an exact unfolded pairing with the genuine transported Fourier
coefficient of an arbitrary quotient `L²` vector. -/
lemma inner_cuspPoincareL2_eq_height (hv : 0 < v) (f : Lp ℂ 2 (quotientArea (u * v)))
    (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ f (cuspPoincareL2 w hu hv n hφ hb hcut) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (surfaceL2Lift (unitary w hu f)) n y)) := by
  rw [inner_cuspPoincareL2]
  exact SpectralProbe.surfaceL2_inner_poincare_eq_height (Nat.mul_pos hu hv) _ n hφ hb hcut

/-- Finite Fourier synthesis at the actual normalized cusp, retaining all true height seeds. -/
def cuspCombinationL2 (hv : 0 < v) (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (hφ : ∀ n ∈ I, Continuous (φ n)) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) : Lp ℂ 2 (quotientArea (u * v)) :=
  (unitary w hu).symm (PoincareBound.combinationL2 (Nat.mul_pos hu hv) I a φ hφ hb hcut)

lemma cuspCombinationL2_synthesis_bound (hv : 0 < v) (I : Finset ℤ) (a : ℤ → ℂ)
    (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n)) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖cuspCombinationL2 w hu hv I a φ hφ hb hcut‖ ^ 2 ≤
      (1 + Real.pi / (((u * v : ℕ) : ℝ) * b)) *
        ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖φ n y‖ ^ 2) := by
  change ‖(unitary w hu).symm _‖ ^ 2 ≤ _
  rw [(unitary w hu).symm.norm_map]
  exact PoincareBound.combinationL2_synthesis_bound (Nat.mul_pos hu hv) I a φ hφ hb hcut

lemma cuspPoincareL2_inner (hv : 0 < v) (n m : ℤ) {φ ψ : ℝ → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ) {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (cuspPoincareL2 w hu hv n hφ hb hφcut) (cuspPoincareL2 w hu hv m hψ hc hψcut) =
      inner ℂ (poincareL2 (Nat.mul_pos hu hv) n hφ hb hφcut)
        (poincareL2 (Nat.mul_pos hu hv) m hψ hc hψcut) :=
  (unitary w hu).symm.inner_map_map _ _

end

end Erdos287.MaassPoincare.CuspTransport
