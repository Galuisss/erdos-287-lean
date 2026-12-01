import Erdos287.RootDistributionReduction.PoissonBlockMellin
import Erdos287.RootDistributionReduction.PoissonPlaneBudget
import Erdos287.Kloosterman

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

def poissonBlockKloostermanSum {ι : Type*} (Q : Finset ι) (c : ι → ℂ)
    (r : ℕ) (M : ℝ) (ε : ℤ) (h b L : ι → ℕ) [∀ t, NeZero (L t)] : ℂ :=
  ∑ t ∈ Q, c t * ((M / (L t : ℝ) : ℝ) : ℂ) *
    𝓕 (DICutoff.schwartzPhi r) (M * (ε * h t : ℤ) / (L t : ℝ)) *
      Kloosterman.sum (L t) (ε * (h t : ZMod (L t))) (b t : ZMod (L t))

/-- All original divisor labels, root residues and reduced-frequency
congruences remain in Q and c. Only the three smooth variables are separated. -/
theorem poissonBlockKloostermanSum_mellin {ι : Type*} (Q : Finset ι) (c : ι → ℂ)
    (r : ℕ) (M : ℝ) (ε : ℤ) (h b L : ι → ℕ) [∀ t, NeZero (L t)]
    {H B C : ℝ} (hH : 0 < H) (hB : 0 < B) (hC : 0 < C)
    (hh : ∀ t ∈ Q, H ≤ (h t : ℝ) ∧ (h t : ℝ) ≤ 2 * H)
    (hb : ∀ t ∈ Q, B ≤ (b t : ℝ) ∧ (b t : ℝ) ≤ 2 * B)
    (hL : ∀ t ∈ Q, C ≤ (L t : ℝ) ∧ (L t : ℝ) ≤ 2 * C)
    (hY : 100 * Real.exp 3 ≤ poissonBlockY H B C) :
    poissonBlockKloostermanSum Q c r M ε h b L =
      (M : ℂ) * ∫ ξ : ℂ,
        poissonPlaneDensity r (poissonBlockFrequency (M * ε) H B / poissonBlockY H B C) ξ *
          ∑ t ∈ Q, (c t * geometricMellinPhase ξ.im ((h t : ℝ) / H)) *
            geometricMellinPhase (-ξ.im) ((b t : ℝ) / B) *
              ((1 / (L t : ℂ)) * Kloosterman.sum (L t)
                (ε * (h t : ZMod (L t))) (b t : ZMod (L t))) *
                  ((poissonBumpLogTest r (poissonBlockY H B C) hY).mellinTwist
                    (-2 * Real.pi * ξ.re)).physical
                      (4 * Real.pi * Real.sqrt ((h t : ℝ) * b t) / (L t : ℝ)) := by
  let Y := poissonBlockY H B C
  let a := poissonBlockFrequency (M * ε) H B / Y
  let g := poissonBumpLogTest r Y hY
  let x (t : ι) := 4 * Real.pi * Real.sqrt ((h t : ℝ) * b t) / (L t : ℝ)
  let K (t : ι) := Kloosterman.sum (L t) (ε * (h t : ZMod (L t))) (b t : ZMod (L t))
  let F (t : ι) (ξ : ℂ) := poissonPlaneDensity r a ξ *
    ((c t * geometricMellinPhase ξ.im ((h t : ℝ) / H)) * geometricMellinPhase (-ξ.im) ((b t : ℝ) / B) *
      ((1 / (L t : ℂ)) * K t) * (g.mellinTwist (-2 * Real.pi * ξ.re)).physical (x t))
  have hp (t : ι) (ht : t ∈ Q) : 0 < x t := by
    have hht := hH.trans_le (hh t ht).1
    have hbt := hB.trans_le (hb t ht).1
    have hLt := hC.trans_le (hL t ht).1
    dsimp only [x]
    positivity
  have hX (t : ι) (ht : t ∈ Q) : 1 ≤ Y * x t ∧ Y * x t ≤ Real.exp 2 := by
    have hw := poissonBlockY_window hH hB hC (hh t ht) (hb t ht) (hL t ht)
    exact ⟨hw.1, hw.2.trans four_le_exp_two⟩
  have hU (t : ι) (ht : t ∈ Q) : (h t : ℝ) / H ∈ Icc (1 : ℝ) 2 :=
    ⟨(le_div_iff₀ hH).mpr (by simpa using (hh t ht).1), (div_le_iff₀ hH).mpr (hh t ht).2⟩
  have hV (t : ι) (ht : t ∈ Q) : (b t : ℝ) / B ∈ Icc (1 : ℝ) 2 :=
    ⟨(le_div_iff₀ hB).mpr (by simpa using (hb t ht).1), (div_le_iff₀ hB).mpr (hb t ht).2⟩
  have hint (t : ι) (ht : t ∈ Q) : Integrable (F t) := by
    have hi := (poissonPlaneDensity_mellin_integrable r a (Y * x t) ((h t : ℝ) / H) ((b t : ℝ) / B)).const_mul
      (c t * (1 / (L t : ℂ)) * K t)
    apply hi.congr
    exact Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only [F, g]
      rw [poissonBumpLogTest_mellin_physical r Y hY (hp t ht) (hX t ht)]
      ring
  have hterm (t : ι) (ht : t ∈ Q) :
      (∫ ξ : ℂ, F t ξ) = c t * (1 / (L t : ℂ)) * K t *
        𝓕 (DICutoff.schwartzPhi r) (M * (ε * h t : ℤ) / (L t : ℝ)) := by
    have hi := poissonBlock_source_mellin_inverse r (M := M * (ε : ℝ)) hH hB hC
      (hh t ht) (hb t ht) (hL t ht) hY
    have he : (M * (ε : ℝ)) * (h t : ℝ) / (L t : ℝ) = M * (ε * h t : ℤ) / (L t : ℝ) := by
      push_cast
      ring
    rw [he] at hi
    rw [hi, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ ↦ by dsimp only [F, a, Y, g, x, K]; ring
  calc
    _ = (M : ℂ) * ∑ t ∈ Q, c t * (1 / (L t : ℂ)) * K t *
        𝓕 (DICutoff.schwartzPhi r) (M * (ε * h t : ℤ) / (L t : ℝ)) := by
      unfold poissonBlockKloostermanSum
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      dsimp only [K]
      push_cast
      ring
    _ = (M : ℂ) * ∑ t ∈ Q, ∫ ξ : ℂ, F t ξ := by
      congr 1
      exact sum_congr rfl (fun t ht ↦ (hterm t ht).symm)
    _ = _ := by
      rw [← integral_finsetSum Q hint]
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only [F, a, Y, g, x, K]
        rw [mul_sum]

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem poissonBlock_source_budget_M26 {N M H B C h L : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hH : 0 < H) (hB : 0 < B) (hC : 0 < C)
    (hh : H ≤ h) (hL : 0 < L) (hLC : L ≤ 2 * C)
    (hf : |M * h / L| ≤ N ^ (2 * DITail.omega)) :
    (∫ ξ : ℂ, N ^ (4 * DITail.omega) * (1 + |ξ.re|) ^ (6 : ℕ) *
      ‖poissonPlaneDensity DICutoff.order (poissonBlockFrequency M H B / poissonBlockY H B C) ξ‖) ≤
        N ^ (40 * DITail.omega) :=
  poissonPlane_source_budget_M26 hN ((poissonBlockFrequency_div_Y_le hH hB hC hh hL hLC).trans hf)

end

end Erdos287.PairPrimeMoment
