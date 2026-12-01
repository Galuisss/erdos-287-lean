import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! The exact Jacobian for the logarithmic DI product coordinates. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

def halfSkew (η : ℝ × ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (p.1, p.2 / 2 + η p.1)

theorem halfSkew_map {η : ℝ × ℝ → ℝ} (hη : Continuous η) :
    Measure.map (halfSkew η) volume = (2 : ℝ≥0∞) • volume := by
  have hmap (a : ℝ) : Measure.map (fun z : ℝ => z / 2 + a) volume =
      (2 : ℝ≥0∞) • volume := by
    rw [show (fun z : ℝ => z / 2 + a) =
        (fun z : ℝ => z + a) ∘ (fun z : ℝ => (1 / 2) * z) by ext z; dsimp; ring,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      Real.map_volume_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num
    rw [Measure.map_smul _ (by fun_prop), map_add_right_eq_self]
  have h := (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
    (g := fun p z => z / 2 + η p) (by fun_prop)
    (Eventually.of_forall (fun p => hmap (η p)))
  change Measure.map (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 / 2 + η p.1)) volume = _
  simpa only [Measure.prod_smul_right, ← Measure.volume_eq_prod, id_eq] using h.map_eq

theorem integral_halfSkew {η : ℝ × ℝ → ℝ} (hη : Continuous η)
    {f : ((ℝ × ℝ) × ℝ) → ℂ} (hf : Continuous f) :
    (∫ p, f (halfSkew η p)) = (2 : ℝ) • ∫ p, f p := by
  rw [← integral_map (by unfold halfSkew; fun_prop) hf.aestronglyMeasurable,
    halfSkew_map hη, integral_smul_measure]
  norm_num

theorem integrable_halfSkew_iff {η : ℝ × ℝ → ℝ} (hη : Continuous η)
    {f : ((ℝ × ℝ) × ℝ) → ℂ} (hf : Continuous f) :
    Integrable (fun p => f (halfSkew η p)) ↔ Integrable f := by
  change Integrable (f ∘ halfSkew η) ↔ Integrable f
  rw [← integrable_map_measure hf.aestronglyMeasurable
    (by unfold halfSkew; fun_prop), halfSkew_map hη]
  exact integrable_smul_measure (by norm_num) (by norm_num)

end

end Erdos287.KuznetsovRadial
