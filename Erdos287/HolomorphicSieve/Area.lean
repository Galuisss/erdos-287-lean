module

public import Erdos287.MaassPoincare.CoordinateIntegration
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Finite hyperbolic area of the actual congruence fundamental domain. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ENNReal Pointwise

def cuspRectangle (a c b : ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ Icc a c ∧ b ≤ z.im}

lemma measurableSet_cuspRectangle (a c b : ℝ) : MeasurableSet (cuspRectangle a c b) :=
  (measurableSet_Icc.preimage UpperHalfPlane.continuous_re.measurable).inter
    (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet

lemma integrableOn_one_cuspRectangle (a c : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun _ : UpperHalfPlane => (1 : ℂ)) (cuspRectangle a c b) := by
  apply (integrableOn_hyperbolic_iff_complex _ _ (measurableSet_cuspRectangle a c b)).mpr
  have he : UpperHalfPlane.coe '' cuspRectangle a c b =
      Complex.measurableEquivRealProd ⁻¹' (Icc a c ×ˢ Ici b) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hw
      exact ⟨⟨w, hb.trans_le hw.2⟩, hw, rfl⟩
  rw [he]
  have hi : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ici b) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by norm_num) hb)
  have hic : IntegrableOn (fun y : ℝ => ((1 / y ^ 2 : ℝ) : ℂ)) (Ici b) := by
    change Integrable (fun y : ℝ => ((1 / y ^ 2 : ℝ) : ℂ)) (volume.restrict (Ici b))
    convert Complex.ofRealCLM.integrable_comp hi using 1
    funext y
    simp only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, one_div, Complex.ofRealCLM_apply]
  have hx : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Icc a c) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  have hp := hx.mul_prod hic
  simp only [one_mul] at hp
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp
  have heF : complexAreaIntegrand (fun _ => (1 : ℂ)) =
      (fun p : ℝ × ℝ => ((1 / p.2 ^ 2 : ℝ) : ℂ)) ∘ Complex.measurableEquivRealProd := by
    funext w
    simp only [Function.comp_apply, complexAreaIntegrand, Complex.real_smul, mul_one]
    rfl
  rw [heF]
  exact (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hp

lemma volume_cuspRectangle_lt_top (a c : ℝ) {b : ℝ} (hb : 0 < b) :
    volume (cuspRectangle a c b) < ⊤ := by
  have hi := integrableOn_one_cuspRectangle a c hb
  have hf := (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℂ) ≠ 0)).mp hi
  exact (by simpa only [Measure.restrict_apply_univ] using hf.measure_univ_lt_top)

lemma volume_fdo_lt_top : volume ModularGroup.fdo < ⊤ := by
  apply (measure_mono (t := cuspRectangle (-1 / 2) (1 / 2) (1 / 2)) ?_).trans_lt
    (volume_cuspRectangle_lt_top _ _ (by norm_num))
  intro z hz
  have hre := abs_lt.mp hz.2
  have him := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
  exact ⟨⟨by linarith [hre.1], hre.2.le⟩, by nlinarith [z.im_pos]⟩

lemma volume_congruenceDomain_lt_top (N : ℕ) [NeZero N] :
    volume (congruenceDomain N) < ⊤ := by
  classical
  let := Fintype.ofFinite (CongruenceCoset N)
  apply (measure_iUnion_le _).trans_lt
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro q hq
  rw [measure_smul]
  exact volume_fdo_lt_top

end

end Erdos287.HolomorphicSieve
