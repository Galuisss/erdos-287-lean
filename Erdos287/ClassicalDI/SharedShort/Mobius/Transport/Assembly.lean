import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.Indices
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.FixedRows

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots DICutoff.order
  Native.actualSharedBeyondBVKernelRow Native.actualSharedStaticPeriod Native.actualSharedLabelStaticPeriod
  naturalKernelRow
set_option maxHeartbeats 1000000
private theorem node_ell_coe {x : ℝ} (i : Node x) : (i.ell : ℕ) = i.1.val := rfl

private theorem node_sum (x : ℝ) (F : Node x → ℂ) :
    (∑ i : Node x, F i) =
      ∑ ell : ↥(Icc 1 (cutoffBound x * cutoffBound x)), ∑ negative : Bool,
        ∑ d : ↥(Icc 1 (gcdBound x)), ∑ dL : ↥d.val.divisors,
          F ⟨ell, (negative, ⟨d, dL⟩)⟩ := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro ell hell
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro negative hn
  rw [Fintype.sum_sigma]

namespace Context
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x M : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S V H Y : ℕ} {β : ℕ → ℂ}

/-- The original finite cutoff family equals the actual full-root gcd/common-left node sources. -/
theorem source_eq_node_sources
    (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β)
    (f : ArithmeticFunction ℂ) (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    g.source f r w L R =
      ∑ i : Node x, (ArithmeticFunction.moebius i.ell : ℂ) *
        (g.nodeData i).unpartitionedSource f r hw hL hR := by
  have he := finiteCutoffOrderedSource_eq_split_kernelRows_M0 hN auxBlock mainBlock S f β g.template_bound
    (Ico V (2 * V)) V (cutoffBound x) (gcdBound x) H g.V_pos g.S_pos (Subset.refl _)
    (retainedLabels x) DICutoff.order r g.upper g.M_pos g.M_lower hw hL hR
    (fun ell hell i z hg => g.upper_valid i z)
  unfold source
  refine he.trans ?_
  rw [node_sum x]
  simp only [node_ell_coe]
  apply finite_sum_to_subtype
  intro ell hell
  simp_rw [← mul_sum]
  apply congrArg ((ArithmeticFunction.moebius ell : ℂ) * ·)
  apply sum_congr rfl
  intro negative hn
  rw [finite_pair_gate_dependent_swap]
  apply finite_sum_to_subtype
  intro d hd
  apply finite_sum_to_subtype
  intro dL hdL
  let ellP : ℕ+ := ⟨ell, (mem_Icc.mp hell).1⟩
  let dLP : ℕ+ := ⟨dL, Nat.pos_of_mem_divisors hdL⟩
  have hf := reduced_root_rows_eq_cutoff_label_boxes hN auxBlock mainBlock S f β (Icc 1 H) V g.V_pos
    g.coefficient_support (retainedLabels x) d dLP (rightDivisor d dLP) ellP
    (mem_Icc.mp hd).1 (signedUnit negative) DICutoff.order r M g.upper hw hL hR
  have hdata : g.nodeData ⟨⟨ell, hell⟩, (negative, ⟨⟨d, hd⟩, ⟨dL, hdL⟩⟩)⟩ =
      g.supportData d hd dLP ellP hdL hell negative := rfl
  have hnd : Node.d ⟨⟨ell, hell⟩, (negative, ⟨⟨d, hd⟩, ⟨dL, hdL⟩⟩)⟩ = d := rfl
  have hnl : Node.left ⟨⟨ell, hell⟩, (negative, ⟨⟨d, hd⟩, ⟨dL, hdL⟩⟩)⟩ = dLP := rfl
  have hne : Node.ell ⟨⟨ell, hell⟩, (negative, ⟨⟨d, hd⟩, ⟨dL, hdL⟩⟩)⟩ = ellP := rfl
  have hnn : Node.negative ⟨⟨ell, hell⟩, (negative, ⟨⟨d, hd⟩, ⟨dL, hdL⟩⟩)⟩ = negative := rfl
  have hel : (ellP : ℕ) = ell := rfl
  have hdl : (dLP : ℕ) = dL := rfl
  rw [hdata]
  simpa only [supportData,
    SupportData.unpartitionedSource, SupportData.periodIndex, SupportData.profileUpper,
    cutoffLabelPairs, upper, signedUnit, hnd, hnl, hne, hnn, hel, hdl,
    rightDivisor_coe d dLP (mem_Icc.mp hd).1 hdL] using hf

/-- The finite cutoff root source is the finite sum of literal compatible native boxes. -/
theorem source_eq_cells
    (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β)
    (f : ArithmeticFunction ℂ) (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    g.source f r w L R =
      ∑ j : g.CellIndex, g.cellCoefficient j * (g.cellData j).source f r hw hL hR :=
  (g.source_eq_node_sources f r hw hL hR).trans (g.node_sources_eq_cells f r hw hL hR)

end Context
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
