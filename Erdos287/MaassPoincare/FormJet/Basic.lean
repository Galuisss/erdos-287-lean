module

public import Erdos287.MaassPoincare.SurfaceFriedrichs
public import Erdos287.MaassPoincare.PeriodizationEnergy.Domain
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

namespace Erdos287.MaassPoincare.FormJet

open MeasureTheory Set
open scoped ContDiff

noncomputable section

abbrev GradientLp (N : ℕ) := Lp ℂ 2 (volume.restrict (congruenceDomain N))

/-- The actual surface value and its two hyperbolically scaled real coordinate derivatives. -/
abbrev Hilbert (N : ℕ) := WithLp 2
  (Lp ℂ 2 (quotientArea N) × WithLp 2 (GradientLp N × GradientLp N))

def weightedDerivative (F : UpperHalfPlane → ℂ) (d : ℂ) (z : UpperHalfPlane) : ℂ :=
  z.im • coordinateDerivative F z d

lemma norm_weightedDerivative_sq (F : UpperHalfPlane → ℂ) (d : ℂ) (z : UpperHalfPlane) :
    ‖weightedDerivative F d z‖ ^ 2 = z.im ^ 2 * ‖coordinateDerivative F z d‖ ^ 2 := by
  rw [weightedDerivative, norm_smul, Real.norm_eq_abs, abs_of_pos z.im_pos, mul_pow]

lemma energy_eq_weightedDerivative_sq (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    PeriodizationEnergy.energy F z =
      ‖weightedDerivative F 1 z‖ ^ 2 + ‖weightedDerivative F Complex.I z‖ ^ 2 := by
  rw [PeriodizationEnergy.energy_eq, norm_weightedDerivative_sq, norm_weightedDerivative_sq]
  ring

lemma weightedDerivative_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F) (d : ℂ) :
    Continuous (weightedDerivative F d) :=
  UpperHalfPlane.continuous_im.smul (hF.coordinateDerivative_continuous.clm_apply continuous_const)

lemma weightedDerivative_memLp {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    MemLp (weightedDerivative F.val d) 2 (volume.restrict (congruenceDomain N)) := by
  apply (memLp_two_iff_integrable_sq_norm (weightedDerivative_continuous F.property.2.1 d).measurable.aestronglyMeasurable).mpr
  apply hE.mono' ((weightedDerivative_continuous F.property.2.1 d).norm.pow 2).measurable.aestronglyMeasurable
  filter_upwards [] with z
  change ‖‖weightedDerivative F.val d z‖ ^ 2‖ ≤ PeriodizationEnergy.energy F.val z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_weightedDerivative_sq, PeriodizationEnergy.energy_eq]
  rcases hd with rfl | rfl
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

def gradientLp {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) : GradientLp N :=
  (weightedDerivative_memLp F hE d hd).toLp (weightedDerivative F.val d)

lemma gradientLp_coe_ae {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    gradientLp F hE d hd =ᵐ[volume.restrict (congruenceDomain N)] weightedDerivative F.val d :=
  (weightedDerivative_memLp F hE d hd).coeFn_toLp

/-- The concrete Hilbert jet of a genuine smooth finite-energy surface function. -/
def jet {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) : Hilbert N :=
  WithLp.toLp 2 (smoothL2Embedding N F,
    WithLp.toLp 2 (gradientLp F hE 1 (Or.inl rfl), gradientLp F hE Complex.I (Or.inr rfl)))

lemma jet_congr {N : ℕ} {F G : smoothL2Domain N} (h : F = G)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N)) : jet F hF = jet G hG := by
  subst G
  rfl

lemma gradientLp_norm_sq {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    ‖gradientLp F hE d hd‖ ^ 2 =
      ∫ z in congruenceDomain N, ‖weightedDerivative F.val d z‖ ^ 2 := by
  rw [PoincareBound.l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [gradientLp_coe_ae F hE d hd] with z hz
  rw [hz]

lemma jet_norm_sq {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) :
    ‖jet F hE‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
      ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hx := (memLp_two_iff_integrable_sq_norm
    (weightedDerivative_continuous F.property.2.1 1).measurable.aestronglyMeasurable).mp
      (weightedDerivative_memLp F hE 1 (Or.inl rfl))
  have hy := (memLp_two_iff_integrable_sq_norm
    (weightedDerivative_continuous F.property.2.1 Complex.I).measurable.aestronglyMeasurable).mp
      (weightedDerivative_memLp F hE Complex.I (Or.inr rfl))
  simp only [jet, WithLp.prod_norm_sq_eq_of_L2]
  change ‖smoothL2Embedding N F‖ ^ 2 +
    (‖gradientLp F hE 1 (Or.inl rfl)‖ ^ 2 + ‖gradientLp F hE Complex.I (Or.inr rfl)‖ ^ 2) = _
  rw [gradientLp_norm_sq, gradientLp_norm_sq, ← integral_add hx hy]
  congr 1
  apply setIntegral_congr_fun (isOpen_congruenceDomain N).measurableSet
  intro z hz
  change ‖weightedDerivative F.val 1 z‖ ^ 2 + ‖weightedDerivative F.val Complex.I z‖ ^ 2 =
    PeriodizationEnergy.energy F.val z
  rw [norm_weightedDerivative_sq, norm_weightedDerivative_sq, PeriodizationEnergy.energy_eq]
  ring

end

end Erdos287.MaassPoincare.FormJet
