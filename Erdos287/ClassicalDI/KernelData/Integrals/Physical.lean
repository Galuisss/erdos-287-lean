import Erdos287.ClassicalDI.KernelData.Integrals.Bounds

namespace Erdos287.ClassicalDI.KernelData.Integrals

noncomputable section

open Erdos287.KernelIntegrals

variable [Profile]

open MeasureTheory Set

theorem map_interval_scaleDown (k : ℝ) {h : ℝ} (hh : 0 < h) :
    (volume.restrict (Ioc 0 (h * (k - 1)))).map (fun t : ℝ ↦ t / h) =
      ENNReal.ofReal h • volume.restrict (Ioc 0 (k - 1)) := by
  have hpre : (fun t : ℝ ↦ t / h) ⁻¹' Ioc 0 (k - 1) = Ioc 0 (h * (k - 1)) := by
    ext t
    simp only [mem_preimage, mem_Ioc, lt_div_iff₀ hh, div_le_iff₀ hh, zero_mul]
    rw [mul_comm (k - 1) h]
  have hmeas : Measurable (fun t : ℝ ↦ t / h) := measurable_id.div_const h
  rw [← hpre, ← Measure.restrict_map hmeas measurableSet_Ioc]
  have heq : (fun t : ℝ ↦ t / h) = (fun t : ℝ ↦ h⁻¹ * t) := by
    ext t
    simp [div_eq_mul_inv, mul_comm]
  rw [heq, Real.map_volume_mul_left (inv_ne_zero (ne_of_gt hh)), inv_inv, abs_of_pos hh]
  exact Measure.restrict_smul _ _ _

theorem pi_const_smul {ι : Type*} [Fintype ι] (h : ℝ)
    (μ : Measure ℝ) [SigmaFinite μ] :
    Measure.pi (fun _ : ι ↦ ENNReal.ofReal h • μ) =
      ENNReal.ofReal h ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ μ) := by
  have : SigmaFinite (ENNReal.ofReal h • μ) := by
    change SigmaFinite ((Real.toNNReal h) • μ)
    infer_instance
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem map_box_scaleDown {ι : Type*} [Fintype ι] (k : ℝ) {h : ℝ} (hh : 0 < h) :
    (boxMeasure ι k h).map (fun t i ↦ t i / h) =
      ENNReal.ofReal h ^ Fintype.card ι • boxMeasure ι k 1 := by
  have hsf : ∀ _ : ι,
      SigmaFinite ((volume.restrict (Ioc 0 (h * (k - 1)))).map (fun t : ℝ ↦ t / h)) := by
    intro i
    rw [map_interval_scaleDown k hh]
    change SigmaFinite ((Real.toNNReal h) • volume.restrict (Ioc 0 (k - 1)))
    infer_instance
  let := hsf
  unfold boxMeasure
  have hmeas : Measurable (fun t : ℝ ↦ t / h) := measurable_id.div_const h
  rw [Measure.pi_map_pi (fun _ : ι ↦ hmeas.aemeasurable)]
  simp_rw [map_interval_scaleDown k hh, one_mul]
  exact pi_const_smul h _

theorem integral_box_scaleDown {ι : Type*} [Fintype ι] (k : ℝ) {h : ℝ} (hh : 0 < h)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    (∫ t, f (fun i ↦ t i / h) ∂boxMeasure ι k h) =
      h ^ Fintype.card ι * ∫ y, f y ∂boxMeasure ι k 1 := by
  rw [← integral_map (by fun_prop : Measurable (fun t : ι → ℝ ↦ fun i ↦ t i / h)).aemeasurable
    hf.aestronglyMeasurable, map_box_scaleDown k hh, integral_smul_measure]
  simp [ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le, smul_eq_mul]

/-- The same kernel integral directly in the physical variables `t`, including
Lebesgue integration over every removed and retained coordinate. -/
def physicalSmoothMoment (k : ℕ) (δ : ℝ) (m n : ℕ) : ℝ :=
  ∫ t : Fin n → ℝ,
    (∫ s : Fin m → ℝ,
      smoothGridKernel k (kernelScale k δ) δ
        (Sum.elim (fun i ↦ s i / kernelScale k δ) (fun i ↦ t i / kernelScale k δ))
      ∂boxMeasure (Fin m) (k + 1) (kernelScale k δ)) ^ 2
    ∂boxMeasure (Fin n) (k + 1) (kernelScale k δ)

theorem physicalSmoothMoment_eq_scaled {k : ℕ} {δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    (m n : ℕ) : physicalSmoothMoment k δ m n = scaledSmoothMoment k δ m n := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast hk
  have hh := kernelScale_pos hkR hδ
  have hin : ∀ t : Fin n → ℝ,
      (∫ s : Fin m → ℝ, smoothGridKernel k (kernelScale k δ) δ
        (Sum.elim (fun i ↦ s i / kernelScale k δ) (fun i ↦ t i / kernelScale k δ))
        ∂boxMeasure (Fin m) (k + 1) (kernelScale k δ)) =
      kernelScale k δ ^ m * smoothMarginal k (kernelScale k δ) δ m n
        (fun i ↦ t i / kernelScale k δ) := by
    intro t
    convert integral_box_scaleDown (ι := Fin m) (k + 1) hh
      ((measurable_smoothGridKernel k (kernelScale k δ) δ).comp (show Measurable
        (fun x : Fin m → ℝ ↦ Sum.elim x (fun i ↦ t i / kernelScale k δ)) from by
          apply measurable_pi_iff.mpr
          intro i
          cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)) using 1
    · rfl
    · simp only [Fintype.card_fin, smoothMarginal, Function.comp_apply]
  unfold physicalSmoothMoment
  simp_rw [hin, mul_pow]
  rw [integral_const_mul, integral_box_scaleDown (k + 1) hh
    ((smoothMarginal_stronglyMeasurable k (kernelScale k δ) δ m n).measurable.pow_const 2)]
  simp only [Fintype.card_fin]
  unfold scaledSmoothMoment smoothMoment
  rw [← pow_mul, ← mul_assoc, ← pow_add, Nat.add_comm (m * 2) n, Nat.mul_comm m 2]

end

end Erdos287.ClassicalDI.KernelData.Integrals
