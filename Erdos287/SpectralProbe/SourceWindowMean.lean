import Erdos287.SpectralProbe.SourceLevelExchange
import Erdos287.SpectralProbe.ExceptionalEnvelope

namespace Erdos287.SpectralProbe

noncomputable section

open Finset Set

set_option backward.isDefEq.respectTransparency false

def positiveSpectralWindowEmbedding (C : ℝ) : (spectralLevelWindow C) ↪ ℕ+ where
  toFun v := ⟨v.val, spectralLevelWindow_pos v.property⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun n : ℕ+ ↦ (n : ℕ)) h

def positiveSpectralWindow (C : ℝ) : Finset ℕ+ :=
  (spectralLevelWindow C).attach.map (positiveSpectralWindowEmbedding C)

theorem mem_positiveSpectralWindow (C : ℝ) (c : ℕ+) :
    c ∈ positiveSpectralWindow C ↔ (c : ℕ) ∈ spectralLevelWindow C := by
  classical
  constructor
  · intro hc
    obtain ⟨v, hv, he⟩ := mem_map.mp hc
    have hh := congrArg (fun n : ℕ+ ↦ (n : ℕ)) he
    change v.val = (c : ℕ) at hh
    exact hh ▸ v.property
  · intro hc
    apply mem_map.mpr
    refine ⟨⟨(c : ℕ), hc⟩, by simp, ?_⟩
    apply Subtype.ext
    rfl

theorem sum_positiveSpectralWindow (C : ℝ) (F : ℕ+ → ℝ) :
    (∑ c ∈ positiveSpectralWindow C, F c) =
      ∑ v : spectralLevelWindow C, F ⟨v.val, spectralLevelWindow_pos v.property⟩ := by
  classical
  rw [positiveSpectralWindow, sum_map, Finset.univ_eq_attach]
  rfl

theorem positiveSpectralWindow_dyadic_disjoint {C : ℝ} (hC : 0 < C)
    {i j : Fin 18} (hij : i ≠ j) :
    Disjoint (positiveSpectralWindow ((2 : ℝ) ^ i.val * C))
      (positiveSpectralWindow ((2 : ℝ) ^ j.val * C)) := by
  classical
  have hsep (i j : Fin 18) (hij : i.val < j.val) (c : ℕ+)
      (hi : c ∈ positiveSpectralWindow ((2 : ℝ) ^ i.val * C))
      (hj : c ∈ positiveSpectralWindow ((2 : ℝ) ^ j.val * C)) : False := by
    have hi' := (mem_positiveSpectralWindow _ c).mp hi
    have hj' := (mem_positiveSpectralWindow _ c).mp hj
    have hu := spectralLevelWindow_upper hi' (by positivity)
    have hl := spectralLevelWindow_lower hj'
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : i.val + 1 ≤ j.val)) hC.le
    have hp' : 2 * ((2 : ℝ) ^ i.val * C) ≤ (2 : ℝ) ^ j.val * C := by
      convert hp using 1 <;> ring
    linarith only [hu, hl, hp']
  apply Finset.disjoint_left.mpr
  intro c hi hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hsep i j hij c hi hj
  · exact hsep j i hji c hj hi

theorem sum_sourceExchangeLevels_le_windows {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    (F : ℕ+ → ℝ) (hF : ∀ c, 0 ≤ F c) :
    (∑ c ∈ sourceExchangeLevels L P Y, F c) ≤
      ∑ i : Fin 18, ∑ v : spectralLevelWindow ((2 : ℝ) ^ i.val * (P * Y / L)),
        F ⟨v.val, spectralLevelWindow_pos v.property⟩ := by
  classical
  let C := P * Y / L
  have hC : 0 < C := div_pos (mul_pos hP hY) hL
  let W : Fin 18 → Finset ℕ+ := fun i ↦ positiveSpectralWindow ((2 : ℝ) ^ i.val * C)
  have hsub : sourceExchangeLevels L P Y ⊆ univ.biUnion W := by
    intro c hc
    have hh := (mem_sourceExchangeLevels L P Y c).mp hc
    obtain ⟨i, hi⟩ := level_exchange_eighteen_windows hC c hh.1 hh.2
    exact mem_biUnion.mpr ⟨i, mem_univ _, (mem_positiveSpectralWindow _ c).mpr hi⟩
  have hdis : Set.PairwiseDisjoint (↑(univ : Finset (Fin 18))) W := by
    intro i hi j hj hij
    exact positiveSpectralWindow_dyadic_disjoint hC hij
  calc
    _ ≤ ∑ c ∈ univ.biUnion W, F c :=
      sum_le_sum_of_subset_of_nonneg hsub (fun c hc hnot ↦ hF c)
    _ = ∑ i : Fin 18, ∑ c ∈ W i, F c := sum_biUnion hdis
    _ = _ := sum_congr rfl (fun i hi ↦ sum_positiveSpectralWindow _ F)

theorem exceptional_source_window_le_twistSup {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (t : ℝ) :
    (∑ c ∈ sourceExchangeLevels L P Y,
      exceptionalSurfaceMass c.pos U Y I (spectralTwist a t) hn0) ≤
        18 * exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0 := by
  classical
  let F : ℕ+ → ℝ := fun c ↦ exceptionalSurfaceMass c.pos U Y I (spectralTwist a t) hn0
  have hC : 0 < P * Y / L := div_pos (mul_pos hP hY) hL
  calc
    _ ≤ ∑ i : Fin 18, ∑ v : spectralLevelWindow ((2 : ℝ) ^ i.val * (P * Y / L)),
        F ⟨v.val, spectralLevelWindow_pos v.property⟩ :=
      sum_sourceExchangeLevels_le_windows hL hP hY F
        (fun c ↦ exceptionalSurfaceMass_nonneg c.pos U hY.le I _ hn0)
    _ ≤ ∑ _i : Fin 18, exceptionalDyadicTwistSup (P * Y / L) U Y I a hn0 := by
      apply sum_le_sum
      intro i hi
      change exceptionalRealMean ((2 : ℝ) ^ i.val * (P * Y / L)) U Y I (spectralTwist a t) hn0 ≤ _
      exact exceptionalRealMean_le_twistSup hC U hU I a hP hY hn0 hnP i t
    _ = _ := by simp

end
end Erdos287.SpectralProbe
