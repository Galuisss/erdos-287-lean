import Erdos287.ClassicalDI.SharedShort.NativeScales.LabelBounds
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.SourceSets

namespace Erdos287.ClassicalDI.SharedShort.NativeScales
noncomputable section
open Finset PairPrimeMoment Mobius.Transport
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}

 theorem supported_pair_card (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (a m S : ℕ) (hS : 0 < S) :
    ((supportedLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN a m S).card : ℝ) ≤
      4 * ((2 : ℝ) ^ a) ^ 2 * ((2 : ℝ) ^ m / S) ^ 2 := by
  have hcount : ((supportedLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN a m S).card : ℝ) ≤
      4 * ((2 ^ a : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ m / S) ^ 2 := by
    apply pair_card_le_window
      (supportedLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN a m S)
      (fun l : Dispersion.ActualDensityLabel A e N Aux WF 1 => l.val)
      Subtype.val_injective (2 ^ a) (by positivity)
    intro p hp l hl
    have hp' := (mem_filter.mp hp).2
    have hls : labelSupport hN a m S l := by
      rcases mem_insert.mp hl with he | he
      · subst l; exact hp'.1
      · have he' := mem_singleton.mp he
        subst l; exact hp'.2
    have ha := label_aux_window hN a m S l hls
    exact ⟨ha.1, ha.2,
      Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good l).2.2.2.1,
      (labelSupport_main_window hN a m S hS l hls).2⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcount

 theorem cutoff_pair_card (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (a m S ell : ℕ) (hS : 0 < S) :
    ((cutoffLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN a m S x ell).card : ℝ) ≤
      4 * ((2 : ℝ) ^ a) ^ 2 * ((2 : ℝ) ^ m / S) ^ 2 := by
  have hbase := supported_pair_card (A := A) (e := e) (Aux := Aux) (WF := WF) hN a m S hS
  have hsub : ((cutoffLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN a m S x ell).card : ℝ) ≤
      ((supportedLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN a m S).card : ℝ) := by
    unfold cutoffLabelPairs
    exact_mod_cast card_filter_le _ _
  exact hsub.trans hbase

end
end Erdos287.ClassicalDI.SharedShort.NativeScales
