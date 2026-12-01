import Erdos287.ClassicalDI.IntervalMean.InitialGeometry
import Erdos287.ClassicalDI.IntervalMean.SmoothRectangle

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open Finset
set_option backward.isDefEq.respectTransparency false

theorem physicalRectangle_Icc_eq_smoothRectangle (q : ℕ+) (Y : ℝ) (A B : ℤ) :
    physicalRectangle q Y (Icc A B)=
      smoothRectangle q Y A A (Icc A B).card (Icc A B).card := by
  unfold physicalRectangle smoothRectangle
  rw [Int.card_Icc,Int.Icc_eq_finset_map]
  simp only [sum_map,Function.Embedding.trans_apply,Nat.castEmbedding_apply,
    addLeftEmbedding_apply,Int.cast_add,Int.cast_natCast]

lemma Icc_rectangle_dyadic {P : ℝ} (hP : 0<P) {A B : ℤ} (hab : A≤B)
    (hIP : InWindow (Icc A B) P) :
    0<A ∧ (A : ℝ)+(((Icc A B).card-1 : ℕ) : ℝ)≤2*(A : ℝ) := by
  have ha := hIP A (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hb := hIP B (mem_Icc.mpr ⟨hab,le_rfl⟩)
  have hlen : (((Icc A B).card-1 : ℕ) : ℤ)=B-A := by rw [Int.card_Icc]; omega
  have hlenR : (((Icc A B).card-1 : ℕ) : ℝ)=(B : ℝ)-A := by exact_mod_cast hlen
  refine ⟨by exact_mod_cast hP.trans_le ha.1,?_⟩
  rw [hlenR]
  linarith

end
end Erdos287.ClassicalDI.IntervalMean
