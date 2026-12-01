module

public import Erdos287.DIBilinear.DyadicCauchy
public import Erdos287.SpectralProbe.TwoExchange.ProductMultiplicity

/-! Divisor multiplicity for the actual closed dyadic pair carrier. -/

@[expose] public section

namespace Erdos287.DIAverage

open DIBilinear SpectralProbe

noncomputable section

lemma closedPair_fst_pos {U V : ℝ} (q : dyadicPairWindow U V) : 0 < q.val.1 := by
  have hp := Finset.mem_product.mp q.property
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1

lemma closedPair_snd_pos {U V : ℝ} (q : dyadicPairWindow U V) : 0 < q.val.2 := by
  have hp := Finset.mem_product.mp q.property
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).1

def closedPairLevel {U V : ℝ} (q : dyadicPairWindow U V) : ℕ+ :=
  ⟨q.val.1 * q.val.2, Nat.mul_pos (closedPair_fst_pos q) (closedPair_snd_pos q)⟩

lemma closedPairLevel_coe {U V : ℝ} (q : dyadicPairWindow U V) :
    ((closedPairLevel q : ℕ+) : ℝ) = (q.val.1 : ℝ) * (q.val.2 : ℝ) := by
  change ((q.val.1 * q.val.2 : ℕ) : ℝ) = _
  exact Nat.cast_mul _ _

lemma closedPairLevel_bounds {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (q : dyadicPairWindow U V) :
    U * V ≤ (closedPairLevel q : ℝ) ∧ (closedPairLevel q : ℝ) ≤ 4 * (U * V) := by
  have hb := dyadicPairWindow_bounds hU hV q
  rw [closedPairLevel_coe]
  refine ⟨mul_le_mul hb.1.1 hb.2.1 hV (hU.trans hb.1.1), ?_⟩
  have hh := mul_le_mul hb.1.2 hb.2.2 (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * U)
  nlinarith

lemma closedPairLevel_fiber_card_le {U V : ℝ} (l : ℕ+) :
    ((Finset.univ : Finset (dyadicPairWindow U V)).filter (fun q => closedPairLevel q = l)).card ≤
      (l : ℕ).divisors.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun q : dyadicPairWindow U V => q.val.1)
  · intro q hq
    have he := (Finset.mem_filter.mp hq).2
    apply Nat.mem_divisors.mpr
    refine ⟨⟨q.val.2, ?_⟩, l.pos.ne'⟩
    exact (congrArg (fun n : ℕ+ => (n : ℕ)) he).symm
  · intro q hq r hr he
    change q.val.1 = r.val.1 at he
    apply Subtype.ext
    apply Prod.ext he
    have hprod := congrArg (fun n : ℕ+ => (n : ℕ))
      ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm)
    change q.val.1 * q.val.2 = r.val.1 * r.val.2 at hprod
    rw [he] at hprod
    exact Nat.eq_of_mul_eq_mul_left (closedPair_fst_pos r) hprod

theorem closedPair_sum_levels_le {U V : ℝ} (J : Finset ℕ+) (f : ℕ+ → ℝ) {F : ℝ}
    (hmap : ∀ q : dyadicPairWindow U V, closedPairLevel q ∈ J)
    (hf : ∀ l ∈ J, 0 ≤ f l) (hdiv : ∀ l ∈ J, ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : dyadicPairWindow U V, f (closedPairLevel q)) ≤ F * ∑ l ∈ J, f l := by
  classical
  have hmap' : ∀ q ∈ (Finset.univ : Finset (dyadicPairWindow U V)), closedPairLevel q ∈ J := fun q _ => hmap q
  rw [← Finset.sum_fiberwise_of_maps_to' hmap' f]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (closedPairLevel_fiber_card_le (U := U) (V := V) l)).trans (hdiv l hl)) (hf l hl)

end
end Erdos287.DIAverage
