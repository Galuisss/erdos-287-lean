import Erdos287.RootDistributionReduction.PeriodicGram
import Erdos287.RootDistributionReduction.UnitRootTruncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory

attribute [local instance] lcmNeZero

theorem unitShortColumn_cast_val (V : Finset ℕ) (β : ℕ → ℂ) (q c Q : ℕ)
    [NeZero q] [NeZero Q] (hqQ : q ∣ Q) (z : ZMod Q) :
    unitShortColumn V β q c ((ZMod.castHom hqQ (ZMod q) z).val) = unitShortColumn V β q c z.val := by
  apply unitShortColumn_congr
  rw [ZMod.natCast_zmod_val]
  have he := congrArg (ZMod.castHom hqQ (ZMod q)) (ZMod.natCast_zmod_val z)
  simpa only [map_natCast] using he.symm

theorem unitDoubleDensity_eq_periodicCorrelation (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitDoubleDensity M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      (M : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
        periodicRootCorrelation q₁ q₂
          (fun z ↦ unitShortColumn V₁ β₁ q₁ c₁ z.val) (fun z ↦ unitShortColumn V₂ β₂ q₂ c₂ z.val) := by
  have hp := unitPairResidueWeight_phase q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ 0
  simp only [Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul] at hp
  have hsum : (∑ z : ZMod (Nat.lcm q₁ q₂), unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ z) =
      ∑ z : ZMod (Nat.lcm q₁ q₂),
        unitShortColumn V₁ β₁ q₁ c₁ ((ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁) z).val) *
          star (unitShortColumn V₂ β₂ q₂ c₂ ((ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂) z).val)) := by
    apply sum_congr rfl
    intro z hz
    simp only [unitPairResidueWeight, unitShortColumn_cast_val]
  rw [unitDoubleDensity, ← hp, hsum, periodicRootCorrelation]
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
  ring

/-- The full signed zero-mode root family is its actual common-period
Gram square, including every original root weight and short coefficient. -/
theorem unitFamilyDensity_eq_gram {ι : Type*} (I : Finset ι) (q c : ι → ℕ)
    [∀ i, NeZero (q i)] (hc : ∀ i, (c i).Coprime (q i)) (C : ι → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (M : ℝ) (Q : ℕ) [NeZero Q] (hQ : ∀ i, q i ∣ Q) :
    (∑ i ∈ I, ∑ j ∈ I, C i * star (C j) * unitDoubleDensity M (q i) (q j) (c i) (c j) V V β β) =
      (M : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
        ((Q : ℂ)⁻¹ * ∑ z : ZMod Q,
          ((‖∑ i ∈ I, C i * unitShortColumn V β (q i) (c i)
            ((ZMod.castHom (hQ i) (ZMod (q i)) z).val)‖ ^ 2 : ℝ) : ℂ)) := by
  classical
  calc
    _ = (M : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
        ∑ i ∈ I, ∑ j ∈ I, periodicRootCorrelation (q i) (q j)
          (fun z ↦ C i * unitShortColumn V β (q i) (c i) z.val)
          (fun z ↦ C j * unitShortColumn V β (q j) (c j) z.val) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [unitDoubleDensity_eq_periodicCorrelation M _ _ _ _ (hc i) (hc j), periodicRootCorrelation_scalar]
      ring
    _ = _ := congrArg (fun z : ℂ ↦ (M : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) * z)
      (periodicGram_eq_average_sq I q
        (fun i z ↦ C i * unitShortColumn V β (q i) (c i) z.val) Q hQ)

end

end Erdos287.PairPrimeMoment
