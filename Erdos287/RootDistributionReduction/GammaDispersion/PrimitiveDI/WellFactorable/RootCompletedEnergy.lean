import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCompletedEnergy
import Erdos287.RootDistributionReduction.TypeIISharedShort.RootEnergy.Final

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  actualDensityResidue actualDensityModulus zeroModeFixedModulus actualDensityWeight
  sieveMarkedCoefficients retainedLabelCarrier
  actualSharedExpandedClassPeriod actualSharedLabelExpandedClassPeriod actualSharedExpandedSquaredSource
  actualSharedLabelSquaredSource actualSharedBeyondBVCompletedCore

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualShared_label_completed_core_energy_M26
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ)
    (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hWF : WF ⊆ typeIWFCarrier N)
    (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (l z : ActualDensityLabel A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hd : 0 < d) (ht : 0 < t) (hℓ : 0 < ℓ)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) :
    ‖∑ a, ∑ b, (actualDensityWeight hN f ⟨l, a⟩ * star (actualDensityWeight hN g ⟨z, b⟩)) *
      actualSharedBeyondBVCompletedCore hN mainBlock S β Ns Hs qF ⟨l, a⟩ ⟨z, b⟩ d dL dR m t ℓ sign r M T Cmin Cmax C
        hw hL hR p x y‖ ^ 2 ≤
      N ^ (8 * DITail.omega) * actualSharedLabelCompletedEnergy β Ns Hs qF l z d dL dR m t ℓ sign p x y := by
  apply actualShared_label_root_pair_energy_M26 hN f g hf hg hAux hWF l z _
    (actualSharedLabelCompletedEnergy_nonneg β Ns Hs qF l z d dL dR m t ℓ ht hℓ sign p x y)
  intro a b
  have he := actualSharedBeyondBVCompletedCore_energy hN mainBlock S β Ns Hs qF ⟨l, a⟩ ⟨z, b⟩
    d dL dR m t ℓ hd ht hℓ sign r hM hT hCmin hC hCC htT htt hw hL hR p x y
  simpa only [actualSharedExpandedClassPeriod_eq_label, actualSharedExpandedSquaredSource_eq_label,
    actualSharedLabelCompletedEnergy] using he

end
end Erdos287.PairPrimeMoment
