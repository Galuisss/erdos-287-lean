import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.OppositeRaw
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedFrequencies
import Erdos287.KuznetsovRadial.SameSignGeometricSymmetry

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear
open scoped Classical

set_option backward.isDefEq.respectTransparency false

def typeISecondCompactPNats (C : ℝ) : Finset ℕ+ :=
  (Icc (1 : ℕ) ⌈5 * C⌉₊).subtype (0 < ·)

def typeISecondWindowPNats (V : ℝ) : Finset ℕ+ :=
  (frequencyWindow V).subtype (0 < ·)

theorem typeISecond_compact_reindex (u v : ℕ+) (C : ℝ)
    (G : MixedModulus (u : ℕ) (v : ℕ) → ℂ) :
    (∑ c ∈ typeISecondCompactPNats C,
      if h : (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
        G (typeISecondMixedModulus u v c h) else 0) =
      ∑ c ∈ typeISecondCCompactModuli (u : ℕ) (v : ℕ) C, G c := by
  let S := typeISecondCompactPNats C
  let T := S.filter (fun c => (u : ℕ).Coprime (DIPoisson.cellModulus v c))
  let F (c : ℕ+) : ℂ := if h : (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
    G (typeISecondMixedModulus u v c h) else 0
  change (∑ c ∈ S, F c) = _
  calc
    _ = ∑ c ∈ T, F c := by
      symm
      apply sum_subset (filter_subset _ _)
      intro c hc hct
      have hn : ¬(u : ℕ).Coprime (DIPoisson.cellModulus v c) := by
        intro h
        exact hct (mem_filter.mpr ⟨hc, h⟩)
      simp only [F, dif_neg hn]
    _ = _ := by
      apply sum_bij (fun c hc => typeISecondMixedModulus u v c (mem_filter.mp hc).2)
      · intro c hc
        have hc' : (c : ℕ) ∈ Icc 1 ⌈5 * C⌉₊ := mem_subtype.mp (mem_filter.mp hc).1
        exact (mem_typeISecondCCompactModuli _).mpr (mem_Icc.mp hc')
      · intro c hc d hd hcd
        exact Subtype.ext (congrArg (fun q : MixedModulus (u : ℕ) (v : ℕ) => q.val) hcd)
      · intro q hq
        have hq' := (mem_typeISecondCCompactModuli q).mp hq
        let c : ℕ+ := ⟨q.val, hq'.1⟩
        have hc : c ∈ S := mem_subtype.mpr (mem_Icc.mpr hq')
        have hcop : (u : ℕ).Coprime (DIPoisson.cellModulus v c) := by
          change (u : ℕ).Coprime ((v : ℕ) * q.val)
          have h := Int.isCoprime_iff_nat_coprime.mp q.property.2
          simpa only [Int.natAbs_natCast] using h
        refine ⟨c, mem_filter.mpr ⟨hc, hcop⟩, ?_⟩
        exact Subtype.ext rfl
      · intro c hc
        simp only [F, dif_pos (mem_filter.mp hc).2]

theorem typeISecond_fixed_pair_sum {U V : ℝ} (u : ℕ)
    (hu : u ∈ frequencyWindow U) (G : ℕ → ℂ) :
    (∑ q : coprimeDyadicPairs U V, if q.val.val.1 = u then G q.val.val.2 else 0) =
      ∑ v ∈ frequencyWindow V, if u.Coprime v then G v else 0 := by
  let S := (univ : Finset (coprimeDyadicPairs U V)).filter (fun q => q.val.val.1 = u)
  let T := (frequencyWindow V).filter (fun v => u.Coprime v)
  calc
    _ = ∑ q ∈ S, G q.val.val.2 := by simp only [S, sum_filter]
    _ = ∑ v ∈ T, G v := by
      apply sum_bij (fun q _ => q.val.val.2)
      · intro q hq
        have he := (mem_filter.mp hq).2
        have hv := (mem_product.mp q.val.property).2
        have hcop := coprimePair_coprime q
        rw [he] at hcop
        exact mem_filter.mpr ⟨hv, hcop⟩
      · intro q hq p hp he
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm) he
      · intro v hv
        have hv' := mem_filter.mp hv
        let q₀ : dyadicPairWindow U V := ⟨(u, v), mem_product.mpr ⟨hu, hv'.1⟩⟩
        let q : coprimeDyadicPairs U V := ⟨q₀, (mem_coprimeDyadicPairs q₀).mpr hv'.2⟩
        exact ⟨q, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      · intro q hq
        rfl
    _ = _ := by simp only [T, sum_filter]

theorem typeISecond_mixed_signs {u v : ℕ} (c : MixedModulus u v)
    (negativeH negativeW : Bool) (h w : ℕ) :
    mixedKloostermanSum c (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h) =
      mixedKloostermanSum c (w : ℤ) (typeIFirstSignedFrequency (Bool.xor negativeH negativeW) h) := by
  cases negativeH <;> cases negativeW <;>
    simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ite_false, ite_true,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
  · simpa only [neg_neg] using KuznetsovRadial.mixedKloostermanSum_neg_neg c (w : ℤ) (-(h : ℤ))
  · exact KuznetsovRadial.mixedKloostermanSum_neg_neg c (w : ℤ) (h : ℤ)

end
end Erdos287.PairPrimeMoment
