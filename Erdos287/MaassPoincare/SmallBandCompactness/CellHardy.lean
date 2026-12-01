module

public import Erdos287.MaassPoincare.SmallBandCompactness.RectangleHardy
public import Erdos287.MaassPoincare.SmallBandCompactness.Cells
public import Erdos287.SpectralGap.Hecke.FiniteEnergy

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

def modularHighStrip : Set UpperHalfPlane := rectangle (Ioo (-(1 / 2)) (1 / 2)) (Ici 2)

def modularTruncation : Set UpperHalfPlane := ModularGroup.fdo ∩ {z | z.im ≤ 4}

lemma modularHighStrip_subset_fdo : modularHighStrip ⊆ ModularGroup.fdo := by
  intro z hz
  refine ⟨?_, abs_lt.mpr hz.1⟩
  rw [Complex.normSq_apply]
  change 1 < z.re * z.re + z.im * z.im
  have hy : (2 : ℝ) ≤ z.im := hz.2
  nlinarith [sq_nonneg z.re]

lemma vertical_energy_le (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2 ≤ PeriodizationEnergy.energy F z := by
  rw [PeriodizationEnergy.energy_eq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

/-- Sharp cusp coercivity on one actual modular fundamental cell. -/
theorem modular_cell_hardy {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hmass : IntegrableOn (fun z => ‖F z‖ ^ 2) ModularGroup.fdo)
    (henergy : IntegrableOn (PeriodizationEnergy.energy F) ModularGroup.fdo) :
    (∫ z in ModularGroup.fdo, ‖F z‖ ^ 2) ≤
      4 * (∫ z in ModularGroup.fdo, PeriodizationEnergy.energy F z) +
      6 * (∫ z in modularTruncation, ‖F z‖ ^ 2) := by
  let L : Set UpperHalfPlane := ModularGroup.fdo ∩ {z | z.im < 2}
  have hlow : L ⊆ modularTruncation := by
    intro z hz
    have hz2 : z.im < 2 := hz.2
    exact ⟨hz.1, show z.im ≤ 4 from by linarith⟩
  have hcore : modularTruncation ⊆ ModularGroup.fdo := inter_subset_left
  have hmasscore := hmass.mono_set hcore
  have hmasstail := hmass.mono_set modularHighStrip_subset_fdo
  have henergytail := henergy.mono_set modularHighStrip_subset_fdo
  have hvertical : IntegrableOn (fun z => z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) modularHighStrip := by
    apply henergytail.mono'
      (((UpperHalfPlane.continuous_im.pow 2).mul
        (hF.verticalDerivative_continuous.norm.pow 2)).measurable.aestronglyMeasurable)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact vertical_energy_le F z
  have hh := rectangle_hardy_collar hF measurableSet_Ioo (by norm_num : (0 : ℝ) < 2)
    hmasstail hvertical
  have hV : (∫ z in modularHighStrip, z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) ≤
      ∫ z in modularHighStrip, PeriodizationEnergy.energy F z :=
    integral_mono_ae hvertical henergytail (Filter.Eventually.of_forall (vertical_energy_le F))
  have hE : (∫ z in modularHighStrip, PeriodizationEnergy.energy F z) ≤
      ∫ z in ModularGroup.fdo, PeriodizationEnergy.energy F z :=
    setIntegral_mono_set henergy (Filter.Eventually.of_forall (PeriodizationEnergy.energy_nonneg F))
      (Filter.Eventually.of_forall modularHighStrip_subset_fdo)
  have hcollar : rectangle (Ioo (-(1 / 2 : ℝ)) (1 / 2)) (Icc (2 : ℝ) (2 * 2)) ⊆
      modularTruncation := by
    intro z hz
    have hz4 : z.im ≤ 2 * 2 := hz.2.2
    exact ⟨modularHighStrip_subset_fdo ⟨hz.1, hz.2.1⟩, show z.im ≤ 4 from by linarith⟩
  have hM : (∫ z in rectangle (Ioo (-(1 / 2 : ℝ)) (1 / 2)) (Icc (2 : ℝ) (2 * 2)), ‖F z‖ ^ 2) ≤
      ∫ z in modularTruncation, ‖F z‖ ^ 2 :=
    setIntegral_mono_set hmasscore (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hcollar)
  have hL : (∫ z in L, ‖F z‖ ^ 2) ≤ ∫ z in modularTruncation, ‖F z‖ ^ 2 :=
    setIntegral_mono_set hmasscore (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hlow)
  have hsplit : ModularGroup.fdo = L ∪ modularHighStrip := by
    ext z
    constructor
    · intro hz
      by_cases hy : z.im < 2
      · exact Or.inl ⟨hz, hy⟩
      · exact Or.inr ⟨abs_lt.mp hz.2, le_of_not_gt hy⟩
    · exact fun hz => hz.elim (fun hl => hl.1) (fun ht => modularHighStrip_subset_fdo ht)
  have hd : Disjoint L modularHighStrip := Set.disjoint_left.mpr (fun z hz ht => not_lt.mpr ht.2 hz.2)
  have hi := setIntegral_union hd (measurableSet_rectangle measurableSet_Ioo measurableSet_Ici)
    (hmass.mono_set (show L ⊆ ModularGroup.fdo from inter_subset_left)) hmasstail
  rw [← hsplit] at hi
  change (∫ z in modularHighStrip, ‖F z‖ ^ 2) ≤
    4 * (∫ z in modularHighStrip, z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) + _ at hh
  linarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
