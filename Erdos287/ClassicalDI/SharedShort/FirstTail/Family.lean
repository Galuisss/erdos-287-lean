import Erdos287.ClassicalDI.SharedShort.FirstTail.SharedPayment

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem actualRootFamily_truncation_M0 {n : ℕ}
    {A : IntegerTemplate sieveDimension} {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ℕ → ArithmeticFunction ℂ)     (hf : ∀ s r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ)
    (hS : S ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : T ⊆ typeIWFCarrier N) {Qcap Rcap Scap : ℝ}
    (hQ0 : 0 ≤ Qcap) (hR0 : 0 ≤ Rcap) (hS0 : 0 ≤ Scap)
    (hQcap : Qcap ≤ N ^ (1 / 10 : ℝ)) (hRcap : Rcap ≤ N ^ (1 / 2 : ℝ))
    (hScap : Scap ≤ N ^ (1 / 2 : ℝ))
    (hAux : ∀ q ∈ S, (q : ℝ) ≤ Qcap) (hWF : ∀ s r, f s r ≠ 0 → (r : ℝ) ≤ Rcap)
    (hQ : ∀ s ∈ Q, 0 < s ∧ (s : ℝ) ≤ Scap)
    {M Y : ℝ} (hM : 1 ≤ M) (hMx : M ≤ N ^ (3 : ℕ)) (hY : 0 < Y) (L R : ℝ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ N ^ (3 : ℕ))
    (hmn : ∀ m ∈ V, ∀ v ∈ V, M * ((m : ℝ) + v) ≤ 10 * Y)
    {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (he : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (he i).val ≤ box (he 0).val) {Vscale : ℝ}
    (hVupper : Vscale ≤ Real.exp (Real.log N / 3))
    (hprodHB : (∏ i, (2 : ℝ) ^ box (he i).val) ≤ 2 * Vscale)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N S T s → Dispersion.ActualDensityRoot A e N S T s → ℕ → ℕ → Prop) :
    let B := (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * Scap * Qcap ^ 2 * Rcap ^ 2
    let F := fun s => typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T s)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V
        (hbRawShortColumn U j a box selection) (mask s) DICutoff.order DICutoff.order
          (show 0 < M from zero_lt_one.trans_le hM) (Y * N ^ (-typeISmoothingExponent)) L R
    ‖actualRootFamily P hN f Q V (hbRawShortColumn U j a box selection) mask
      DICutoff.order DICutoff.order (show 0 < M from zero_lt_one.trans_le hM)
        (Y * N ^ (-typeISmoothingExponent)) L R -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N M B⌋₊,
        ∑ s ∈ Q, if h = 0 then 0 else F s h‖ ≤ N ^ (-77 : ℝ) := by
  dsimp only
  rw [actualRootFamily_poisson]
  exact actual_hb_boxed_frequency_tail_M0 hN hD P hP f hf S T Q hS hT
    hQ0 hR0 hS0 hQcap hRcap hScap hAux hWF hQ hM hMx hY L R V hV hmn
    hk U j a box selection he hmax hVupper hprodHB mask

end
end Erdos287.ClassicalDI.SharedShort
