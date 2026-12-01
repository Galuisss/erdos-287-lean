import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootColumnIntegral

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order actualDensityLabels retainedAuxiliaryRoots
  actualDensityModulus actualDensityResidue actualDensityWeight actualSharedBeyondBVCompletedCore
  actualSharedBeyondBVProfileRowIntegrand actualSharedBeyondBVKernelRow

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedCompletedRootColumn_weight_integrable
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF] (hNs : ∀ k ∈ Ns, k < qF)
    (l z : ActualDensityLabel A e N Aux WF 1) (d : ℕ) (dL dR m t ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin) (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (U : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)
        ((d : ℝ) * M) T Cmin Cmax q.1 q.2.2 : ℂ) *
      actualSharedCompletedRootColumn hN mainBlock S f f β Ns Hs qF l z d dL dR m t ℓ sign r M T Cmin Cmax C hw hL hR q.1 q.2.1 q.2.2)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have hC₀ : 0 < C := (mul_pos_iff_of_pos_left (by exact_mod_cast hd : (0 : ℝ) < d)).mp (hCmin.trans_le hC)
  have hi := integrable_finsetSum (univ : Finset {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1})
    (fun a ha ↦ integrable_finsetSum (univ : Finset {b : ℕ // b ∈ retainedAuxiliaryRoots A e z.val.1})
      (fun b hb ↦ actualSharedBeyondBVProfileRowIntegrand_joint_integrable hN mainBlock S f β Ns Hs
        ⟨l, a⟩ ⟨z, b⟩ d dL dR m t ℓ hd t.pos sign r hM hC₀ U hw hL hR))
  exact hi.congr (Filter.Eventually.of_forall fun q ↦ actualSharedCompletedRootColumn_profile_point hN mainBlock S f β Ns Hs qF hNs l z
    d dL dR m t ℓ hd hS sign r hM hT hCmin hC hCC htT htt hw hL hR q.1 q.2.1 q.2.2)

end
end Erdos287.PairPrimeMoment
