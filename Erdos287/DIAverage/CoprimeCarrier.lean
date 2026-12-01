module

public import Erdos287.DIBilinear.DyadicCauchy
public import Erdos287.CuspNormalizer.Matrix

/-! The actual coprime dyadic carrier and its canonical normalized cusp data. -/

@[expose] public section

namespace Erdos287.DIAverage

noncomputable section

open DIBilinear

def coprimeDyadicPairs (U V : ℝ) : Finset (dyadicPairWindow U V) :=
  Finset.univ.filter (fun q => q.val.1.Coprime q.val.2)

lemma mem_coprimeDyadicPairs {U V : ℝ} (q : dyadicPairWindow U V) :
    q ∈ coprimeDyadicPairs U V ↔ q.val.1.Coprime q.val.2 := by
  simp only [coprimeDyadicPairs, Finset.mem_filter, Finset.mem_univ, true_and]

lemma coprimePair_coprime {U V : ℝ} (q : coprimeDyadicPairs U V) :
    q.val.val.1.Coprime q.val.val.2 :=
  (mem_coprimeDyadicPairs q.val).mp q.property

def coprimeNormalizer {U V : ℝ} (q : coprimeDyadicPairs U V) :
    CuspNormalizer.Data q.val.val.1 q.val.val.2 :=
  CuspNormalizer.cuspData _ _ (coprimePair_coprime q)

lemma coprimePair_left_pos {U V : ℝ} (q : coprimeDyadicPairs U V) : 0 < q.val.val.1 := by
  have hp := Finset.mem_product.mp q.val.property
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1

lemma coprimePair_right_pos {U V : ℝ} (q : coprimeDyadicPairs U V) : 0 < q.val.val.2 := by
  have hp := Finset.mem_product.mp q.val.property
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).1

end
end Erdos287.DIAverage
