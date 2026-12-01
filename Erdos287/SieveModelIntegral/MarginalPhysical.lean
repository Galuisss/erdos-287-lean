import Erdos287.SieveModelIntegral.Physical

/-! Positive-orthant marginals and the exact physical `I/J/L` normalization. -/

namespace Erdos287.SieveModelIntegral

noncomputable section

open MeasureTheory Set Filter KernelIntegrals

theorem orthantIntegral_eq_box {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (h : ℝ) (f : (ι → ℝ) → E)
    (hzero : ∀ u i, h * k ≤ u i → f u = 0) :
    (∫ u, f u ∂positiveOrthantMeasure ι) = ∫ u, f u ∂boxMeasure ι (k + 1) h := by
  rw [positiveOrthantMeasure_eq_restrict, boxMeasure_eq_restrict]
  have hsubset : (Set.univ.pi fun _ : ι => Ioc (0 : ℝ) (h * ((k : ℝ) + 1 - 1))) ⊆
      (Set.univ.pi fun _ : ι => Ioi (0 : ℝ)) := by
    intro u hu i hi
    exact (hu i hi).1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) hsubset
  intro u hu
  have hpos : ∀ i, 0 < u i := fun i => hu.1 i (Set.mem_univ i)
  have hnot : ¬∀ i, u i ≤ h * ((k : ℝ) + 1 - 1) := by
    intro hle
    exact hu.2 (fun i _ => ⟨hpos i, hle i⟩)
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  exact hzero u i (by simpa using (lt_of_not_ge hi).le)

def orthantMarginal (k m n : ℕ) (h δ : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∫ v : Fin m → ℝ, physicalKernel k h δ (Sum.elim v u) ∂positiveOrthantMeasure (Fin m)

theorem orthantMarginal_eq_box (k m n : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) (u : Fin n → ℝ) :
    orthantMarginal k m n h δ u =
      ∫ v : Fin m → ℝ, physicalKernel k h δ (Sum.elim v u) ∂boxMeasure (Fin m) (k + 1) h := by
  apply orthantIntegral_eq_box
  intro v i hi
  exact physicalKernel_eq_zero_of_coord_ge k hh δ (Sum.inl i) hi

theorem orthantMarginal_eq_zero_of_coord_ge (k m n : ℕ) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) (u : Fin n → ℝ) (i : Fin n) (hi : h * k ≤ u i) :
    orthantMarginal k m n h δ u = 0 := by
  unfold orthantMarginal
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro v
  exact physicalKernel_eq_zero_of_coord_ge k hh δ (Sum.inr i) hi

theorem orthantMarginal_mass_eq_physical {k : ℕ} {δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    (m n : ℕ) :
    (∫ u : Fin n → ℝ, orthantMarginal k m n (kernelScale k δ) δ u ^ 2
      ∂positiveOrthantMeasure (Fin n)) = physicalSmoothMoment k δ m n := by
  have hh : 0 < kernelScale k δ := kernelScale_pos (by exact_mod_cast hk) hδ
  have hout := orthantIntegral_eq_box (ι := Fin n) k (kernelScale k δ)
    (fun u => orthantMarginal k m n (kernelScale k δ) δ u ^ 2)
    (fun u i hi => by
      rw [orthantMarginal_eq_zero_of_coord_ge k m n hh δ u i hi,
        zero_pow (by decide : 2 ≠ 0)])
  rw [hout]
  simp_rw [orthantMarginal_eq_box k m n hh δ]
  unfold physicalSmoothMoment
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  apply congrArg (fun x : ℝ => x ^ 2)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  unfold physicalKernel
  apply congrArg (smoothGridKernel k (kernelScale k δ) δ)
  funext i
  cases i <;> rfl

theorem orthantMarginal_mass_eq_scaled {k : ℕ} {δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    (m n : ℕ) :
    (∫ u : Fin n → ℝ, orthantMarginal k m n (kernelScale k δ) δ u ^ 2
      ∂positiveOrthantMeasure (Fin n)) = scaledSmoothMoment k δ m n := by
  rw [orthantMarginal_mass_eq_physical hk hδ m n, physicalSmoothMoment_eq_scaled hk hδ]

end

end Erdos287.SieveModelIntegral
