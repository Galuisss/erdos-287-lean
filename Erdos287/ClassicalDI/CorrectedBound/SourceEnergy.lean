import Erdos287.ClassicalDI.CorrectedBound.AveragedMass
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Geometry

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset SpectralProbe PairPrimeMoment DIAverage DIBilinear DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem firstFamilyEnergy_congr {U V P Z : ℝ} (hZ : 0 < Z)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hab : ∀ n ∈ I, a n = b n) (q : coprimeDyadicPairs U V) :
    firstFamilyEnergy P Z I a hn0 q = firstFamilyEnergy P Z I b hn0 q := by
  unfold firstFamilyEnergy
  rw [MellinBudget.surfaceMass_congr _ hZ I a b hn0 hab]
  congr 2
  exact sum_congr rfl (fun n hn => by rw [hab n hn])

theorem source_positive_column_eq {P : ℝ} (ξ : ℂ) {n : ℤ}
    (hn : n ∈ natCarrier (frequencyWindow P)) :
    natCoefficient (typeISecondCHColumn P ξ) n =
      geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P) := by
  obtain ⟨m, _, rfl⟩ := mem_image.mp hn
  simp only [natCoefficient, typeISecondCHColumn, Int.ofNat_eq_natCast,
    Int.toNat_natCast, Int.natAbs_natCast]

theorem source_firstFamilyEnergy_bound {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (natCarrier (frequencyWindow P))
        (natCoefficient (typeISecondCHColumn P ξ))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) q) ≤
      MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ := by
  have hc : ((natCarrier (frequencyWindow P)).card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr (card_image_le : (natCarrier (frequencyWindow P)).card ≤
      (frequencyWindow P).card)).trans (frequencyWindow_card hP.le)
  have hh := phase_firstFamilyEnergy_mass hU hV hP hZ hF
    (natCarrier (frequencyWindow P)) (MellinBudget.frequencyWindow_isInterval hP)
    (MellinBudget.frequencyWindow_inWindow hP)
    (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) hc ξ hdiv
  convert hh using 1
  apply sum_congr rfl
  intro q _
  exact firstFamilyEnergy_congr hZ _ _ _ _ (fun n hn => source_positive_column_eq ξ hn) q

theorem negativeFrequencyWindow_eq_image (P : ℝ) :
    negativeFrequencyWindow P =
      (natCarrier (frequencyWindow P)).image (fun n => -n) := by
  simp only [negativeFrequencyWindow, natCarrier, image_image, Function.comp_def,
    Int.ofNat_eq_natCast]

theorem source_negative_firstFamilyEnergy_bound {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (negativeFrequencyWindow P) (typeISecondCHColumnInt P ξ)
        (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)) q) ≤
      MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ := by
  have hc : ((natCarrier (frequencyWindow P)).card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr (card_image_le : (natCarrier (frequencyWindow P)).card ≤
      (frequencyWindow P).card)).trans (frequencyWindow_card hP.le)
  have hh := negative_phase_firstFamilyEnergy_mass hU hV hP hZ hF
    (natCarrier (frequencyWindow P)) (MellinBudget.frequencyWindow_isInterval hP)
    (MellinBudget.frequencyWindow_inWindow hP)
    (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) hc ξ hdiv
  change (∑ q : coprimeDyadicPairs U V,
    firstFamilyEnergy P Z (negativeFrequencyWindow P)
      (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
      (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)) q) ≤ _
  simpa only [negativeFrequencyWindow_eq_image] using hh

end

end Erdos287.ClassicalDI.CorrectedBound
