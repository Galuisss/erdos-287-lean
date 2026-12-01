import Erdos287.ClassicalDI.KernelData.Integrals.Physical

namespace Erdos287.ClassicalDI.KernelData.Integrals

noncomputable section

open Erdos287.KernelIntegrals

variable [Profile]

open Set

local instance (α : Type*) : DecidableEq α := Classical.decEq α

theorem rectangleTensor_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (h : ℝ) (y : κ → ℝ) : rectangleTensor h (fun i ↦ y (e i)) = rectangleTensor h y :=
  e.prod_comp (fun i ↦ g (y i / h))

theorem gridCutoff_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (k : ℕ) (h δ : ℝ) (y : κ → ℝ) :
    gridCutoff k h δ (fun i ↦ y (e i)) = gridCutoff k h δ y := by
  classical
  let E : (ι → Fin k) ≃ (κ → Fin k) := e.arrowCongr (Equiv.refl (Fin k))
  unfold gridCutoff
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  have hs : (∑ i : κ, (((E j) i : ℕ) + 1 : ℝ)) = ∑ i : ι, ((j i : ℕ) + 1 : ℝ) := by
    rw [← e.sum_comp]
    simp [E, Equiv.arrowCongr_apply]
  have hp : gridWeight (E j) y = gridWeight j (fun i ↦ y (e i)) := by
    unfold gridWeight
    rw [← e.prod_comp]
    simp [E, Equiv.arrowCongr_apply]
  rw [hs, hp]

theorem smoothGridKernel_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (k : ℕ) (h δ : ℝ) (y : κ → ℝ) :
    smoothGridKernel k h δ (fun i ↦ y (e i)) = smoothGridKernel k h δ y := by
  rw [smoothGridKernel, gridCutoff_equiv e, rectangleTensor_equiv e]
  rfl

def physicalKernel {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) (t : ι → ℝ) : ℝ :=
  smoothGridKernel k h δ (fun i ↦ t i / h)

theorem physicalKernel_tensor_sum {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) (t : ι → ℝ) :
    physicalKernel k h δ t = ∑ j : ι → Fin k,
      if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then
        ∏ i, (xi (j i) (t i / h) * g (t i / h)) else 0 := by
  classical
  unfold physicalKernel smoothGridKernel gridCutoff rectangleTensor
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · simp only [gridWeight, Finset.prod_mul_distrib, div_one]
  · simp

theorem physicalKernel_contDiffOn {ι : Type*} [Fintype ι] (k : ℕ) {h : ℝ} (hh : 0 < h)
    (δ : ℝ) {r : ℕ∞} : ContDiffOn ℝ r (physicalKernel (ι := ι) k h δ) {t | ∀ i, 0 ≤ t i} := by
  apply (smoothGridKernel_contDiffOn k h δ).comp
    (show ContDiffOn ℝ r (fun t : ι → ℝ ↦ fun i ↦ t i / h) _ from (by fun_prop : ContDiff ℝ r _).contDiffOn)
  intro t ht i
  exact div_nonneg (ht i) hh.le

theorem physicalKernel_eq_zero_of_sum_gt {ι : Type*} [Fintype ι] (k : ℕ) {h δ : ℝ}
    (hh : 0 < h) {t : ι → ℝ} (ht : δ < ∑ i, t i) : physicalKernel k h δ t = 0 := by
  apply smoothGridKernel_eq_zero_of_sum_gt hh.le
  have heq : coordinateSum h (fun i ↦ t i / h) = ∑ i, t i := by
    unfold coordinateSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  rw [heq]
  exact ht

theorem physicalKernel_eq_zero_of_coord_ge {ι : Type*} [Fintype ι] (k : ℕ) {h : ℝ}
    (hh : 0 < h) (δ : ℝ) {t : ι → ℝ} (i : ι) (ht : h * k ≤ t i) :
    physicalKernel k h δ t = 0 := by
  apply smoothGridKernel_eq_zero_of_coord_ge h δ i
  apply (le_div_iff₀ hh).mpr
  simpa [mul_comm] using ht

end

end Erdos287.ClassicalDI.KernelData.Integrals
