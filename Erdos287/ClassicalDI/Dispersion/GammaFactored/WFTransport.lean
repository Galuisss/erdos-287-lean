import Erdos287.ClassicalDI.Dispersion.GammaFactored.SharedRow
import Erdos287.ClassicalDI.Dispersion.GammaFactored.WFFubini
import Erdos287.ClassicalDI.SharedShort.WFRow

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  actualDensityLabels retainedAuxiliaryRoots SieveModel.markedCoefficients retainedLabelCarrier

 theorem pairCarrier_aux_sum (P : Finset (ℕ × ℕ)) (Aux : Finset ℕ)
    (hP : P.image Prod.snd ⊆ Aux) (q : ℕ) (F : ℕ → ℂ) :
    (∑ a ∈ P.image Prod.snd, if (q, a) ∈ P then F a else 0) =
      ∑ a ∈ Aux, if (q, a) ∈ P then F a else 0 := by
  classical
  apply sum_subset hP
  intro a ha hnot
  have hn : (q, a) ∉ P := fun hp => hnot (mem_image.mpr ⟨(q, a), hp, rfl⟩)
  exact ite_eq_right hn

 theorem actualWFRow_eq_coprime_points {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ)
    (B : ℕ) (U V : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ)
    (hP : P.image Prod.snd ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) :
    SharedShort.actualWFRow A e N hN P f g (Icc 1 B) U (Icc 1 B) V α β =
      ∑ u ∈ U, α u * ∑ v ∈ V, β u v * unitWFCoprimePoint A e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P B B (u * v) := by
  classical
  unfold SharedShort.actualWFRow
  simp_rw [actualPairCarrierUnitShortRow_eq_labels, unitShortLabel_coprime, unitShortLabel_eq_points]
  rw [finite_wf_row_transport (Icc 1 B) U (P.image Prod.snd) (Icc 1 B) V
    (fun s => squarefreeArithmeticFactor g s) α β (fun r s a => (r * s, a) ∈ P)
    (fun r s => if r.Coprime s then (1 : ℂ) else 0)
    (fun r s a u v => unitLabelPoint A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f s a r (u * v))]
  simp_rw [pairCarrier_aux_sum P _ hP]
  rfl

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
