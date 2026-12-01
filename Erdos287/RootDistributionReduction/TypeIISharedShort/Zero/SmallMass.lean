import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.SmallPair
import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.LabelMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIISharedSmallZeroLabelMass (F A₁ A₂ R₁ R₂ E J H rPhi r Mshort : ℕ)
    (C : Finset ℕ) (M w L R : ℝ) (β : ℕ → ℂ) : ℝ :=
  ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r₂ ∈ Icc 1 R₂, ∑ r₁ ∈ Icc 1 R₁,
    ∑ s ∈ C.filter (fun s => Nat.gcd (F * a₁ * r₁) (F * a₂ * r₂) * s ≤ H),
      zeroModeLabelPairKernel (F * s) E J rPhi r Mshort M w L R β (a₁, r₁) (a₂, r₂)

theorem typeIISharedSmallZeroLabelMass_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (F S A₁ A₂ R₁ R₂ E J r rPhi : ℕ) (hF : 0 < F) (hS : 0 < S)
    (C : Finset ℕ) (hCS : ∀ s ∈ C, S ≤ s)
    {w M : ℝ} (hw : 0 < w) (hM : 0 ≤ M) (L R : ℝ) :
    typeIISharedSmallZeroLabelMass F A₁ A₂ R₁ R₂ E J H rPhi r ⌊2 * V⌋₊ C M w L R
      (hbRawShortColumn U j a box selection) ≤
      ((60 * M * V ^ 2 / S) * (2 + v) ^ 65552 * (1 + Real.log H) ^ 2 *
        Real.exp (-Real.sqrt v / 4)) * typeIISharedZeroLabelMass F A₁ A₂ R₁ R₂ E J := by
  let K := (60 * M * V ^ 2 / S) * (2 + v) ^ (65552 : ℕ) * (1 + Real.log H) ^ (2 : ℕ) *
    Real.exp (-Real.sqrt v / 4)
  have hfixed (a₁ : ℕ) (ha₁ : a₁ ∈ Icc 1 A₁) (a₂ : ℕ) (ha₂ : a₂ ∈ Icc 1 A₂)
      (r₂ : ℕ) (hr₂ : r₂ ∈ Icc 1 R₂) (r₁ : ℕ) (hr₁ : r₁ ∈ Icc 1 R₁) :
      (∑ s ∈ C.filter (fun s => Nat.gcd (F * a₁ * r₁) (F * a₂ * r₂) * s ≤ H),
        zeroModeLabelPairKernel (F * s) E J rPhi r ⌊2 * V⌋₊ M w L R
          (hbRawShortColumn U j a box selection) (a₁, r₁) (a₂, r₂)) ≤
      K * ((a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
        (r₂.divisors.card : ℝ) ^ J * (r₁.divisors.card : ℝ) ^ J * (F * a₂ * r₂).divisors.card /
          (Nat.lcm (F * a₁ * r₁) (F * a₂ * r₂) : ℝ)) := by
    let A := F * a₁ * r₁
    let B := F * a₂ * r₂
    let W := ((a₁.divisors.card : ℝ) ^ E * (r₁.divisors.card : ℝ) ^ J) *
      ((a₂.divisors.card : ℝ) ^ E * (r₂.divisors.card : ℝ) ^ J)
    have hA : 0 < A := Nat.mul_pos (Nat.mul_pos hF (mem_Icc.mp ha₁).1) (mem_Icc.mp hr₁).1
    have hB : 0 < B := Nat.mul_pos (Nat.mul_pos hF (mem_Icc.mp ha₂).1) (mem_Icc.mp hr₂).1
    have hh := mul_le_mul_of_nonneg_left
      (typeIIShared_small_pair_physical_bound hk U j a box selection e hmax hv hVlower hVupper hprod hbox
        H hH A B S r rPhi hA hB hS C hCS hw hM L R)
      (show 0 ≤ W by dsimp only [W]; positivity)
    rw [mul_sum] at hh
    convert hh using 1
    · apply sum_congr rfl
      intro s hs
      have h₁ : F * s * a₁ * r₁ = A * s := by dsimp only [A]; ring
      have h₂ : F * s * a₂ * r₂ = B * s := by dsimp only [B]; ring
      simp only [zeroModeLabelPairKernel, h₁, h₂]
      rfl
    · dsimp only [K, W, A, B]
      generalize (2 + v) ^ (65552 : ℕ) = X
      generalize (1 + Real.log H) ^ (2 : ℕ) = Y
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  unfold typeIISharedSmallZeroLabelMass
  apply (sum_le_sum fun a₁ ha₁ => sum_le_sum fun a₂ ha₂ => sum_le_sum fun r₂ hr₂ =>
    sum_le_sum fun r₁ hr₁ => hfixed a₁ ha₁ a₂ ha₂ r₂ hr₂ r₁ hr₁).trans_eq
  simp only [typeIISharedZeroLabelMass, K, mul_sum]

end
end Erdos287.PairPrimeMoment
