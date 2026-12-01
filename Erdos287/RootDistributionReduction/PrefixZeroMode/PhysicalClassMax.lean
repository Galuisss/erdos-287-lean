import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawShortBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

def physicalProductRatioError (rPhi r M : ℕ) (w₁ L₁ R₁ w₂ L₂ R₂ longScale : ℝ)
    (a b : ℕ → ℂ) (q₁ q₂ : ℕ) (ρ : (ZMod (Nat.gcd q₁ q₂))ˣ) : ℂ :=
  ∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * ratioError (Icc 1 M) (Icc 1 M)
    (coprimeCoefficient q₁ (smoothProductWindowCoefficient r w₁ L₁ R₁ (longScale * x) a))
    (coprimeCoefficient q₂ (smoothProductWindowCoefficient r w₂ L₂ R₂ (longScale * x) b))
    (Nat.gcd q₁ q₂) ρ

def physicalProductRatioClassMax (rPhi r M : ℕ) (w₁ L₁ R₁ w₂ L₂ R₂ longScale : ℝ)
    (a b : ℕ → ℂ) (q₁ q₂ : ℕ) : ℝ :=
  ⨆ ρ : (ZMod (Nat.gcd q₁ q₂))ˣ,
    ‖physicalProductRatioError rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b q₁ q₂ ρ‖

theorem norm_physicalProductRatioError_le_max (rPhi r M : ℕ) (w₁ L₁ R₁ w₂ L₂ R₂ longScale : ℝ)
    (a b : ℕ → ℂ) (q₁ q₂ : ℕ) (hq₂ : 0 < q₂) (ρ : (ZMod (Nat.gcd q₁ q₂))ˣ) :
    ‖physicalProductRatioError rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b q₁ q₂ ρ‖ ≤
      physicalProductRatioClassMax rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b q₁ q₂ := by
  letI : NeZero (Nat.gcd q₁ q₂) := ⟨(Nat.gcd_pos_of_pos_right _ hq₂).ne'⟩
  exact le_ciSup (Set.finite_range (fun ρ : (ZMod (Nat.gcd q₁ q₂))ˣ ↦
    ‖physicalProductRatioError rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b q₁ q₂ ρ‖)).bddAbove ρ

theorem physicalProductRatioClassMax_nonneg (rPhi r M : ℕ) (w₁ L₁ R₁ w₂ L₂ R₂ longScale : ℝ)
    (a b : ℕ → ℂ) (q₁ q₂ : ℕ) (hq₂ : 0 < q₂) :
    0 ≤ physicalProductRatioClassMax rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b q₁ q₂ :=
  (norm_nonneg _).trans (norm_physicalProductRatioError_le_max rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b q₁ q₂ hq₂ 1)

theorem finite_unit_class_maximizers (g : ℕ → ℕ) (hg : ∀ r, 0 < g r)
    (F : ∀ r, (ZMod (g r))ˣ → ℂ) :
    ∃ ρ : ∀ r, (ZMod (g r))ˣ, ∀ r,
      ‖F r (ρ r)‖ = ⨆ ρ' : (ZMod (g r))ˣ, ‖F r ρ'‖ := by
  classical
  have hh (r : ℕ) : ∃ ρ : (ZMod (g r))ˣ, ‖F r ρ‖ = ⨆ ρ' : (ZMod (g r))ˣ, ‖F r ρ'‖ := by
    letI : NeZero (g r) := ⟨(hg r).ne'⟩
    exact exists_eq_ciSup_of_finite
  choose ρ hρ using hh
  exact ⟨ρ, hρ⟩

/-- The original HB zero-mode fibre is bounded uniformly over every actual root class,
with its physical integral taken before the finite class maximum. -/
theorem hbRaw_physical_class_max_small_fibre_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (A B R J r rPhi : ℕ) (hA : 0 < A) (hB : 0 < B)
    {w₁ w₂ longScale : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hscale : 0 ≤ longScale)
    (L₁ R₁ L₂ R₂ : ℝ) :
    (∑ t ∈ (Icc 1 R).filter (fun t ↦ Nat.gcd (A * t) B ≤ H),
      (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
        physicalProductRatioClassMax rPhi r ⌊2 * V⌋₊ w₁ L₁ R₁ w₂ L₂ R₂ longScale
          (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * t) B) ≤
      45 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 3) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  obtain ⟨ρ, hρ⟩ := finite_unit_class_maximizers (fun t ↦ Nat.gcd (A * t) B)
    (fun t ↦ Nat.gcd_pos_of_pos_right _ hB)
    (fun t ρ ↦ physicalProductRatioError rPhi r ⌊2 * V⌋₊ w₁ L₁ R₁ w₂ L₂ R₂ longScale
      (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * t) B ρ)
  have he (t : ℕ) : physicalProductRatioClassMax rPhi r ⌊2 * V⌋₊ w₁ L₁ R₁ w₂ L₂ R₂ longScale
      (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * t) B =
      ‖physicalProductRatioError rPhi r ⌊2 * V⌋₊ w₁ L₁ R₁ w₂ L₂ R₂ longScale
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * t) B (ρ t)‖ := (hρ t).symm
  simp_rw [he]
  exact hbBoxRight_raw_self_small_gcd_fibre_phi_bound hk U j a box selection e hmax hv hVlower hVupper hprod hbox
    H hH A B R J r rPhi hA hB hw₁ hw₂ hscale L₁ R₁ L₂ R₂ ρ

end

end Erdos287.PairPrimeMoment
