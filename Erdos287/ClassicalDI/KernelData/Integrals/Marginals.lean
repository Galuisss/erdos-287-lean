import Erdos287.ClassicalDI.KernelData.Integrals.SmoothMoments

namespace Erdos287.ClassicalDI.KernelData.Integrals

noncomputable section

open Erdos287.KernelIntegrals

variable [Profile]

open MeasureTheory Set

instance boxMeasure_sigmaFinite (ι : Type*) [Fintype ι] (k h : ℝ) :
    SigmaFinite (boxMeasure ι k h) := by
  unfold boxMeasure
  infer_instance

theorem rectangleTensor_sum {α β : Type*} [Fintype α] [Fintype β]
    (x : α → ℝ) (y : β → ℝ) :
    rectangleTensor 1 (Sum.elim x y) = rectangleTensor 1 x * rectangleTensor 1 y := by
  simp [rectangleTensor, Fintype.prod_sum_type]

def smoothMarginal (k : ℕ) (h δ : ℝ) (m n : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∫ x : Fin m → ℝ, smoothGridKernel k h δ (Sum.elim x y) ∂boxMeasure (Fin m) (k + 1) 1

def smoothMoment (k : ℕ) (h δ : ℝ) (m n : ℕ) : ℝ :=
  ∫ y : Fin n → ℝ, smoothMarginal k h δ m n y ^ 2 ∂boxMeasure (Fin n) (k + 1) 1

theorem smoothMarginal_stronglyMeasurable (k : ℕ) (h δ : ℝ) (m n : ℕ) :
    StronglyMeasurable (smoothMarginal k h δ m n) := by
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
      smoothGridKernel k h δ (Sum.elim p.2 p.1)) :=
    (measurable_smoothGridKernel k h δ).comp (by
      apply measurable_pi_iff.mpr
      intro i
      cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right

theorem integrable_kernel_slice {m n k : ℕ} (h δ b : ℝ) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) :
    Integrable (fun x : Fin m → ℝ ↦ smoothGridKernel k h δ (Sum.elim x y))
      (boxMeasure (Fin m) b 1) := by
  apply integrable_box_of_continuousOn
  apply (smoothGridKernel_contDiffOn k h δ (n := 0)).continuousOn.comp
    (show ContinuousOn (fun x : Fin m → ℝ ↦ Sum.elim x y) _ from (by
      apply continuous_pi
      intro i
      cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop : Continuous _).continuousOn)
  intro x hx i
  cases i with
  | inl i => exact hx.1 i
  | inr i => exact hy i

theorem rectangleTensor_nonneg {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : ∀ i, 0 ≤ y i) : 0 ≤ rectangleTensor 1 y := by
  apply Finset.prod_nonneg
  intro i _
  unfold g
  simp only [div_one]
  exact div_nonneg zero_le_one (by linarith [hy i])

theorem integrable_rectangleTensor {ι : Type*} [Fintype ι] (b : ℝ) :
    Integrable (rectangleTensor (ι := ι) 1) (boxMeasure ι b 1) := by
  apply integrable_box_of_continuousOn
  unfold rectangleTensor g
  simp only [div_one]
  apply continuousOn_finsetProd
  intro i _
  apply continuousOn_const.div (continuousOn_const.add (continuousOn_apply i _))
  intro y hy
  change 1 + y i ≠ 0
  have hi := hy.1 i
  change 0 ≤ y i at hi
  linarith

theorem smoothMarginal_nonneg {k m n : ℕ} (h δ : ℝ) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) : 0 ≤ smoothMarginal k h δ m n y := by
  apply integral_nonneg_of_ae
  filter_upwards [box_ae_mem (ι := Fin m) (k + 1)] with x hx
  apply smoothGridKernel_nonneg
  intro i
  cases i with
  | inl i => exact (hx i).1.le
  | inr i => exact hy i

theorem smoothMarginal_upper {k m n : ℕ} (hk : 0 < k) (h δ : ℝ) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) :
    smoothMarginal k h δ m n y ≤ Real.log (k + 1) ^ m * rectangleTensor 1 y := by
  calc
    _ ≤ ∫ x : Fin m → ℝ, rectangleTensor 1 x * rectangleTensor 1 y
        ∂boxMeasure (Fin m) (k + 1) 1 := by
      apply integral_mono_ae (integrable_kernel_slice h δ _ hy)
        ((integrable_rectangleTensor _).mul_const _)
      filter_upwards [box_ae_mem (ι := Fin m) (k + 1)] with x hx
      rw [← rectangleTensor_sum]
      apply smoothGridKernel_le_rectangle hk
      intro i
      cases i with
      | inl i => exact (hx i).1.le
      | inr i => exact hy i
    _ = _ := by
      rw [integral_mul_const, integral_rectangleTensor
        (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ k + 1) (by norm_num)]
      simp

theorem integrable_smoothMarginal_sq (k m n : ℕ) (h δ b : ℝ) (hk : 0 < k) :
    Integrable (fun y : Fin n → ℝ ↦ smoothMarginal k h δ m n y ^ 2)
      (boxMeasure (Fin n) b 1) := by
  apply ((integrable_rectangleTensor_sq b).const_mul (Real.log (k + 1) ^ (2 * m))).mono_nonneg
    ((smoothMarginal_stronglyMeasurable k h δ m n).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [box_ae_mem (ι := Fin n) b] with y hy
  change smoothMarginal k h δ m n y ^ 2 ≤ _
  have hb := smoothMarginal_upper (m := m) hk h δ (fun i ↦ (hy i).1.le)
  have hn := smoothMarginal_nonneg (k := k) (m := m) h δ (fun i ↦ (hy i).1.le)
  have hs := pow_le_pow_left₀ hn hb 2
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm m 2] using hs

theorem smoothMoment_upper {k m n : ℕ} (hk : 0 < k) (h δ : ℝ) :
    smoothMoment k h δ m n ≤ Real.log (k + 1) ^ (2 * m) * mass (k + 1) ^ n := by
  calc
    _ ≤ ∫ y : Fin n → ℝ, Real.log (k + 1) ^ (2 * m) * rectangleTensor 1 y ^ 2
        ∂boxMeasure (Fin n) (k + 1) 1 := by
      apply integral_mono_ae (integrable_smoothMarginal_sq _ _ _ _ _ _ hk)
        ((integrable_rectangleTensor_sq _).const_mul _)
      filter_upwards [box_ae_mem (ι := Fin n) (k + 1)] with y hy
      have hb := smoothMarginal_upper (m := m) hk h δ (fun i ↦ (hy i).1.le)
      have hn := smoothMarginal_nonneg (k := k) (m := m) h δ (fun i ↦ (hy i).1.le)
      simpa only [mul_pow, ← pow_mul, Nat.mul_comm m 2] using pow_le_pow_left₀ hn hb 2
    _ = _ := by
      rw [integral_const_mul, integral_rectangleTensor_sq
        (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ k + 1) (by norm_num)]
      simp

theorem smoothMarginal_lower {k m n : ℕ} {h δ : ℝ} (hk : 1 < k) (hh : 0 ≤ h)
    (hmargin : h * m * ((k : ℝ) - 1) + 2 * h * (m + n) ≤ δ / 20)
    {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (k : ℝ) - 1)
    (hys : coordinateSum h y ≤ 19 * δ / 20) :
    Real.log k ^ m * rectangleTensor 1 y ≤ smoothMarginal k h δ m n y := by
  have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.le]; norm_num
  have heq : (∫ x : Fin m → ℝ, smoothGridKernel k h δ (Sum.elim x y)
      ∂boxMeasure (Fin m) k 1) = Real.log k ^ m * rectangleTensor 1 y := by
    calc
      _ = ∫ x : Fin m → ℝ, rectangleTensor 1 x * rectangleTensor 1 y
          ∂boxMeasure (Fin m) k 1 := by
        apply integral_congr_ae
        filter_upwards [box_ae_mem (ι := Fin m) k] with x hx
        rw [← rectangleTensor_sum]
        apply smoothGridKernel_eq_rectangle (by omega) hh
        · intro i
          cases i with
          | inl i => exact ⟨(hx i).1.le, (hx i).2.trans_eq hc.symm⟩
          | inr i => exact ⟨(hy i).1, (hy i).2.trans_eq hc.symm⟩
        · have hxsum : coordinateSum h x ≤ h * m * ((k : ℝ) - 1) := by
            unfold coordinateSum
            calc
              _ ≤ h * ∑ _ : Fin m, ((k : ℝ) - 1) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hx i).2) hh
              _ = _ := by simp; ring
          have hsplit : coordinateSum h (Sum.elim x y) = coordinateSum h x + coordinateSum h y := by
            simp [coordinateSum, Fintype.sum_sum_type, mul_add]
          rw [hsplit]
          simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
          linarith
      _ = _ := by
        rw [integral_mul_const, integral_rectangleTensor (by exact_mod_cast hk.le) (by norm_num)]
        simp
  rw [← heq]
  apply integral_mono_measure (boxMeasure_mono (by linarith))
  · filter_upwards [box_ae_mem (ι := Fin m) (k + 1)] with x hx
    apply smoothGridKernel_nonneg
    intro i
    cases i with
    | inl i => exact (hx i).1.le
    | inr i => exact (hy i).1
  · exact integrable_kernel_slice h δ _ (fun i ↦ (hy i).1)

theorem smoothMoment_lower {k m n : ℕ} {δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    (hn : n ≤ k)
    (hmargin : kernelScale k δ * m * ((k : ℝ) - 1) +
      2 * kernelScale k δ * (m + n) ≤ δ / 20) :
    (1 - 324 / (Real.log k) ^ 2) * Real.log k ^ (2 * m) * mass k ^ n ≤
      smoothMoment k (kernelScale k δ) δ m n := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast hk
  have hh := kernelScale_pos hkR hδ
  have hs : MeasurableSet {y : Fin n → ℝ |
      coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20} :=
    measurableSet_le (by unfold coordinateSum; fun_prop) measurable_const
  have hlog : 0 ≤ Real.log k ^ (2 * m) := by positivity
  calc
    _ ≤ Real.log k ^ (2 * m) *
        ∫ y in {y : Fin n → ℝ | coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20},
          rectangleTensor 1 y ^ 2 ∂boxMeasure (Fin n) k 1 := by
      have hb := retained_rectangle_integral_ge (ι := Fin n) hkR hδ
        (by simpa using (show (n : ℝ) ≤ k by exact_mod_cast hn))
      simp only [Fintype.card_fin] at hb
      convert mul_le_mul_of_nonneg_left hb hlog using 1
      ring
    _ = ∫ y in {y : Fin n → ℝ | coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20},
        Real.log k ^ (2 * m) * rectangleTensor 1 y ^ 2 ∂boxMeasure (Fin n) k 1 :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ y in {y : Fin n → ℝ | coordinateSum (kernelScale k δ) y ≤ 19 * δ / 20},
        smoothMarginal k (kernelScale k δ) δ m n y ^ 2 ∂boxMeasure (Fin n) k 1 := by
      apply integral_mono_ae ((integrable_rectangleTensor_sq _).const_mul _).restrict
        (integrable_smoothMarginal_sq _ _ _ _ _ _ (by omega)).restrict
      filter_upwards [ae_restrict_of_ae (box_ae_mem (ι := Fin n) k), ae_restrict_mem hs] with y hy hyr
      have hyl := smoothMarginal_lower hk hh.le hmargin
        (fun i ↦ ⟨(hy i).1.le, (hy i).2⟩) hyr
      have hn0 : 0 ≤ Real.log k ^ m * rectangleTensor 1 y :=
        mul_nonneg (by positivity) (rectangleTensor_nonneg (fun i ↦ (hy i).1.le))
      simpa only [mul_pow, ← pow_mul, Nat.mul_comm m 2] using pow_le_pow_left₀ hn0 hyl 2
    _ ≤ ∫ y : Fin n → ℝ, smoothMarginal k (kernelScale k δ) δ m n y ^ 2
        ∂boxMeasure (Fin n) k 1 :=
      setIntegral_le_integral (integrable_smoothMarginal_sq _ _ _ _ _ _ (by omega))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    _ ≤ smoothMoment k (kernelScale k δ) δ m n := by
      apply integral_mono_measure (boxMeasure_mono (by linarith))
      · exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
      · exact integrable_smoothMarginal_sq _ _ _ _ _ _ (by omega)

end

end Erdos287.ClassicalDI.KernelData.Integrals
