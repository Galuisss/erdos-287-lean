import Erdos287.ClassicalDI.Moments145.Analytic.Model.MarginalNormalization

/-! Marked-coordinate models in the original `Fin k` Fourier variables. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open Complex MeasureTheory Filter KernelData.Coefficients Erdos287.KernelIntegrals KernelData.Integrals

local instance reindexDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

theorem kernelMellinDensity_reindex {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (h δ : ℝ) (s : Fin k → ℝ) :
    KernelData.Coefficients.kernelMellinDensity k h δ s = marginalDensity k m n h δ (fun i => s (e i)) := by
  let E : ((Fin m ⊕ Fin n) → Fin k) ≃ (Fin k → Fin k) := e.arrowCongr (Equiv.refl (Fin k))
  unfold KernelData.Coefficients.kernelMellinDensity marginalDensity
  rw [← E.sum_comp]
  apply Finset.sum_congr (by ext j; simp)
  intro j _
  have hsum : (∑ i : Fin k, (((E j) i : ℕ) + 1 : ℝ)) =
      ∑ i : Fin m ⊕ Fin n, ((j i : ℕ) + 1 : ℝ) := by
    rw [← e.sum_comp]
    simp only [E, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
  have hprod : (∏ i : Fin k, KernelData.Coefficients.mellinDensity h ((E j) i) (s i)) =
      ∏ i : Fin m ⊕ Fin n, KernelData.Coefficients.mellinDensity h (j i) (s (e i)) := by
    rw [← e.prod_comp]
    simp only [E, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
  rw [hsum, hprod]
  rfl

def markedPoleModel {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (N h δ : ℝ)
    (st : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  KernelData.Coefficients.kernelMellinDensity k h δ st.1 * KernelData.Coefficients.kernelMellinDensity k h δ st.2 *
    ∏ i : Fin n, ZetaApprox.coordinatePoleFactor
      (KernelData.Coefficients.mellinShift N (st.1 (e (.inr i)))) (KernelData.Coefficients.mellinShift N (st.2 (e (.inr i))))

theorem markedPoleModel_integral_reindex {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (N h δ : ℝ) :
    (∫ st, markedPoleModel e N h δ st) = ∫ st, marginalPoleModel k m n N h δ st := by
  let C := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e
  let P := C.prodCongr C
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) e
  have hmpP : MeasurePreserving P volume volume := hmp.prod hmp
  have heval (s : (Fin m ⊕ Fin n) → ℝ) (i : Fin m ⊕ Fin n) : C s (e i) = s i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin k => ℝ) e s i
  have hd (s : (Fin m ⊕ Fin n) → ℝ) : KernelData.Coefficients.kernelMellinDensity k h δ (C s) = marginalDensity k m n h δ s := by
    simpa only [heval] using kernelMellinDensity_reindex e h δ (C s)
  rw [← hmpP.integral_comp' (markedPoleModel e N h δ)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro st
  change KernelData.Coefficients.kernelMellinDensity k h δ (C st.1) * KernelData.Coefficients.kernelMellinDensity k h δ (C st.2) *
      (∏ i : Fin n, ZetaApprox.coordinatePoleFactor
        (KernelData.Coefficients.mellinShift N (C st.1 (e (.inr i)))) (KernelData.Coefficients.mellinShift N (C st.2 (e (.inr i))))) = _
  rw [hd, hd]
  simp_rw [heval]
  rfl

theorem markedPoleModel_integral {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {δ N : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hN : 1 < N) :
    (Real.log N : ℂ) ^ n * (∫ st, markedPoleModel e N (kernelScale k δ) δ st) =
      (KernelData.Integrals.scaledSmoothMoment k δ m n : ℂ) := by
  rw [markedPoleModel_integral_reindex]
  exact normalized_marginalModel_integral hk hδ hN m n

end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
