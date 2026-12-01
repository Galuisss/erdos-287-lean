module

public import Erdos287.MaassPoincare.FormJet.Basic

@[expose] public section

namespace Erdos287.MaassPoincare.FormJet

open MeasureTheory

noncomputable section

lemma weightedDerivative_add {F G : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hG : CoordinateSmooth G) (d : ℂ) (z : UpperHalfPlane) :
    weightedDerivative (F + G) d z = weightedDerivative F d z + weightedDerivative G d z := by
  simp only [weightedDerivative, coordinateDerivative_add hF hG, add_apply, smul_add]

lemma weightedDerivative_sub {F G : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hG : CoordinateSmooth G) (d : ℂ) (z : UpperHalfPlane) :
    weightedDerivative (F - G) d z = weightedDerivative F d z - weightedDerivative G d z := by
  simp only [weightedDerivative, StripEnergyDensity.coordinateDerivative_sub hF hG, sub_apply, smul_sub]

lemma weightedDerivative_smul {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (c d : ℂ) (z : UpperHalfPlane) :
    weightedDerivative (c • F) d z = c • weightedDerivative F d z := by
  simp only [weightedDerivative, coordinateDerivative_smul hF c, smul_apply]
  exact smul_comm _ _ _

lemma gradientLp_add {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N))
    (hFG : IntegrableOn (PeriodizationEnergy.energy (F + G).val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    gradientLp (F + G) hFG d hd = gradientLp F hF d hd + gradientLp G hG d hd := by
  apply Lp.ext
  filter_upwards [gradientLp_coe_ae (F + G) hFG d hd, gradientLp_coe_ae F hF d hd,
    gradientLp_coe_ae G hG d hd, Lp.coeFn_add (gradientLp F hF d hd) (gradientLp G hG d hd)] with z hz hFz hGz hsum
  rw [hz, hsum, Pi.add_apply, hFz, hGz]
  exact weightedDerivative_add F.property.2.1 G.property.2.1 d z

lemma gradientLp_sub {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N))
    (hFG : IntegrableOn (PeriodizationEnergy.energy (F - G).val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    gradientLp (F - G) hFG d hd = gradientLp F hF d hd - gradientLp G hG d hd := by
  apply Lp.ext
  filter_upwards [gradientLp_coe_ae (F - G) hFG d hd, gradientLp_coe_ae F hF d hd,
    gradientLp_coe_ae G hG d hd, Lp.coeFn_sub (gradientLp F hF d hd) (gradientLp G hG d hd)] with z hz hFz hGz hsum
  rw [hz, hsum, Pi.sub_apply, hFz, hGz]
  exact weightedDerivative_sub F.property.2.1 G.property.2.1 d z

lemma gradientLp_smul {N : ℕ} (F : smoothL2Domain N) (c : ℂ)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hcF : IntegrableOn (PeriodizationEnergy.energy (c • F).val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    gradientLp (c • F) hcF d hd = c • gradientLp F hF d hd := by
  apply Lp.ext
  filter_upwards [gradientLp_coe_ae (c • F) hcF d hd, gradientLp_coe_ae F hF d hd,
    Lp.coeFn_smul c (gradientLp F hF d hd)] with z hz hFz hsum
  rw [hz, hsum, Pi.smul_apply, hFz]
  exact weightedDerivative_smul F.property.2.1 c d z

lemma jet_add {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N))
    (hFG : IntegrableOn (PeriodizationEnergy.energy (F + G).val) (congruenceDomain N)) :
    jet (F + G) hFG = jet F hF + jet G hG := by
  unfold jet
  rw [map_add, gradientLp_add F G hF hG hFG, gradientLp_add F G hF hG hFG]
  rfl

lemma jet_sub {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N))
    (hFG : IntegrableOn (PeriodizationEnergy.energy (F - G).val) (congruenceDomain N)) :
    jet (F - G) hFG = jet F hF - jet G hG := by
  unfold jet
  rw [map_sub, gradientLp_sub F G hF hG hFG, gradientLp_sub F G hF hG hFG]
  rfl

lemma jet_smul {N : ℕ} (F : smoothL2Domain N) (c : ℂ)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hcF : IntegrableOn (PeriodizationEnergy.energy (c • F).val) (congruenceDomain N)) :
    jet (c • F) hcF = c • jet F hF := by
  unfold jet
  rw [map_smul, gradientLp_smul F c hF hcF, gradientLp_smul F c hF hcF]
  rfl

lemma energy_integrable_sub {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N)) :
    IntegrableOn (PeriodizationEnergy.energy (F - G).val) (congruenceDomain N) := by
  have hm (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
      MemLp (weightedDerivative (F - G).val d) 2 (volume.restrict (congruenceDomain N)) := by
    apply ((weightedDerivative_memLp F hF d hd).sub (weightedDerivative_memLp G hG d hd)).ae_eq
    filter_upwards [] with z
    exact (weightedDerivative_sub F.property.2.1 G.property.2.1 d z).symm
  have hx := (memLp_two_iff_integrable_sq_norm
    (weightedDerivative_continuous (F - G).property.2.1 1).measurable.aestronglyMeasurable).mp (hm 1 (Or.inl rfl))
  have hy := (memLp_two_iff_integrable_sq_norm
    (weightedDerivative_continuous (F - G).property.2.1 Complex.I).measurable.aestronglyMeasurable).mp (hm Complex.I (Or.inr rfl))
  apply (hx.add hy).congr
  filter_upwards [] with z
  exact (energy_eq_weightedDerivative_sq (F - G).val z).symm

lemma dist_jet_sq {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N)) :
    dist (jet F hF) (jet G hG) ^ 2 =
      ‖smoothL2Embedding N F - smoothL2Embedding N G‖ ^ 2 +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy (F - G).val z := by
  rw [dist_eq_norm, ← jet_sub F G hF hG (energy_integrable_sub F G hF hG), jet_norm_sq, map_sub]

end

end Erdos287.MaassPoincare.FormJet
