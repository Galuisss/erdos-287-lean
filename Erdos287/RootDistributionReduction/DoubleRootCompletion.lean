import Erdos287.RootDistributionReduction.DoubleCompletion
import Erdos287.RootDistributionReduction.SingleRootTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

def pairedResiduePhase (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) : ℂ := by
  classical
  exact ∑ u : ZMod (Nat.lcm q₁ q₂), if
      (u.val : ZMod q₁) * (v₁ : ZMod q₁) = (c₁ : ZMod q₁) ∧
      (u.val : ZMod q₂) * (v₂ : ZMod q₂) = (c₂ : ZMod q₂) then
    ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) * u) else 0

theorem productRootFrequency_eq_residue_phase (M : ℝ) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (h : ℤ) :
    productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ h =
      (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) * (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) * pairedResiduePhase q₁ q₂ c₁ c₂ v₁ v₂ h := by
  classical
  unfold pairedResiduePhase
  have he (u : ZMod (Nat.lcm q₁ q₂)) := double_product_indicator q₁ q₂ c₁ c₂ v₁ v₂ hc₁ hc₂
    (u.val : ℤ) (ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) * u))
  simp only [Int.cast_natCast] at he
  simp_rw [he]
  unfold productRootFrequency doubleRootFrequency
  by_cases hv : v₁.Coprime q₁ ∧ v₂.Coprime q₂
  · simp only [ite_eq_left hv]
    by_cases hcomp : longInverseResidue q₁ c₁ v₁ ≡ longInverseResidue q₂ c₂ v₂ [MOD Nat.gcd q₁ q₂]
    · simp only [dite_eq_left hcomp]
      let a := mergedRootResidue q₁ q₂ (longInverseResidue q₁ c₁ v₁) (longInverseResidue q₂ c₂ v₂) hcomp
      have heq (u : ZMod (Nat.lcm q₁ q₂)) :
          ((u.val : ℤ) ≡ (a : ℤ) [ZMOD Nat.lcm q₁ q₂]) ↔ u = (a : ZMod (Nat.lcm q₁ q₂)) := by
        rw [Int.natCast_modEq_iff, ← ZMod.natCast_eq_natCast_iff u.val a (Nat.lcm q₁ q₂)]
        simp only [ZMod.natCast_zmod_val]
      change _ = (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) *
        ∑ u : ZMod (Nat.lcm q₁ q₂), if ((u.val : ℤ) ≡ (a : ℤ) [ZMOD Nat.lcm q₁ q₂]) then
          ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) * u) else 0
      simp only [heq]
      rw [sum_eq_single (a : ZMod (Nat.lcm q₁ q₂))]
      · simp only [ite_true, Complex.real_smul]
        rw [fourier_nat_residue]
        simp only [Complex.ofReal_div, Complex.ofReal_natCast, a]
        ring
      · intro u hu hne
        exact ite_eq_right hne
      · simp
    · simp only [dite_eq_right hcomp, sum_const_zero, mul_zero]
  · simp only [ite_eq_right hv, sum_const_zero, mul_zero]

theorem sum_zmod_eq_sum_units (q : ℕ) [NeZero q] (F : ZMod q → ℂ)
    (hz : ∀ z, ¬IsUnit z → F z = 0) : (∑ z : ZMod q, F z) = ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  classical
  have he : (∑ u : (ZMod q)ˣ, F (u : ZMod q)) = ∑ z ∈ (univ : Finset (ZMod q)).filter IsUnit, F z := by
    apply sum_bij (fun (u : (ZMod q)ˣ) _ ↦ (u : ZMod q))
    · intro u hu; exact mem_filter.mpr ⟨mem_univ _, u.isUnit⟩
    · intro u hu v hv huv; exact Units.val_injective huv
    · intro z hz
      obtain ⟨u, hu⟩ := (mem_filter.mp hz).2
      exact ⟨u, mem_univ _, hu⟩
    · intro u hu; rfl
  rw [he]
  symm
  apply sum_subset (filter_subset _ _)
  intro z hz' hn
  apply hz
  intro hu
  exact hn (mem_filter.mpr ⟨hz', hu⟩)

theorem unit_product_inverse_reduction (q Q : ℕ) [NeZero q] [NeZero Q] (hq : q ∣ Q)
    (u : (ZMod Q)ˣ) (c v : ℕ) :
    (u.val.val : ZMod q) * (v : ZMod q) = (c : ZMod q) ↔
      (v : ZMod q) = (c : ZMod q) * (ZMod.castHom hq (ZMod q)) (↑u⁻¹ : ZMod Q) := by
  let f := ZMod.castHom hq (ZMod q)
  have hu : (u.val.val : ZMod q) = f (u : ZMod Q) := by
    have he := congrArg f (ZMod.natCast_zmod_val (u : ZMod Q))
    simpa only [map_natCast] using he
  have hmul : f (u : ZMod Q) * f (↑u⁻¹ : ZMod Q) = 1 := by
    rw [← map_mul]
    change f (u.val * u.inv) = 1
    rw [u.val_inv, map_one]
  have hinv : f (↑u⁻¹ : ZMod Q) * f (u : ZMod Q) = 1 := by rw [mul_comm]; exact hmul
  rw [hu]
  constructor
  · intro h
    calc
      _ = f (↑u⁻¹ : ZMod Q) * (f (u : ZMod Q) * (v : ZMod q)) := by rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [h]; ring
  · intro h
    rw [h]
    calc
      _ = (c : ZMod q) * (f (u : ZMod Q) * f (↑u⁻¹ : ZMod Q)) := by ring
      _ = _ := by rw [hmul, mul_one]

theorem pairedResiduePhase_eq_units (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (h : ℤ) :
    pairedResiduePhase q₁ q₂ c₁ c₂ v₁ v₂ h =
      ∑ u : (ZMod (Nat.lcm q₁ q₂))ˣ, if
        (v₁ : ZMod q₁) = (c₁ : ZMod q₁) *
          (ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) (↑u⁻¹ : ZMod (Nat.lcm q₁ q₂)) ∧
        (v₂ : ZMod q₂) = (c₂ : ZMod q₂) *
          (ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) (↑u⁻¹ : ZMod (Nat.lcm q₁ q₂)) then
        ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) * (u : ZMod (Nat.lcm q₁ q₂))) else 0 := by
  classical
  unfold pairedResiduePhase
  rw [sum_zmod_eq_sum_units]
  · apply sum_congr (by ext u; simp)
    intro u hu
    have h₁ := unit_product_inverse_reduction q₁ (Nat.lcm q₁ q₂) (Nat.dvd_lcm_left q₁ q₂) u c₁ v₁
    have h₂ := unit_product_inverse_reduction q₂ (Nat.lcm q₁ q₂) (Nat.dvd_lcm_right q₁ q₂) u c₂ v₂
    simp only [h₁, h₂]
  · intro z hz
    apply ite_eq_right
    intro hroot
    have h₁ := isUnit_of_mul_isUnit_left (hroot.1.symm ▸ (ZMod.isUnit_iff_coprime c₁ q₁).mpr hc₁)
    have h₂ := isUnit_of_mul_isUnit_left (hroot.2.symm ▸ (ZMod.isUnit_iff_coprime c₂ q₂).mpr hc₂)
    have hcop := ((ZMod.isUnit_iff_coprime z.val q₁).mp h₁).mul_right
      ((ZMod.isUnit_iff_coprime z.val q₂).mp h₂)
    have hL := Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul q₁ q₂) hcop
    exact hz (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val (Nat.lcm q₁ q₂)).mpr hL)

theorem weighted_paired_gate (q₁ q₂ : ℕ) (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ)
    (x₁ : ZMod q₁) (x₂ : ZMod q₂) (z : ℂ) :
    (∑ v₁ ∈ V₁, ∑ v₂ ∈ V₂, β₁ v₁ * star (β₂ v₂) *
      (if (v₁ : ZMod q₁) = x₁ ∧ (v₂ : ZMod q₂) = x₂ then z else 0)) =
      z * shortResidueProfile V₁ β₁ q₁ x₁ * shortResidueProfile V₂ (fun v ↦ star (β₂ v)) q₂ x₂ := by
  classical
  simp only [shortResidueProfile, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v₁ hv₁
  apply sum_congr rfl
  intro v₂ hv₂
  by_cases h₁ : (v₁ : ZMod q₁) = x₁ <;> by_cases h₂ : (v₂ : ZMod q₂) = x₂ <;>
    simp_all only [eq_comm, and_self, true_and, false_and, and_false, ite_true, ite_false, zero_mul, mul_zero] <;> ring

theorem pairedResiduePhase_weighted (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (V₁ V₂ : Finset ℕ)
    (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    (∑ v₁ ∈ V₁, ∑ v₂ ∈ V₂, β₁ v₁ * star (β₂ v₂) * pairedResiduePhase q₁ q₂ c₁ c₂ v₁ v₂ h) =
      completedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h := by
  classical
  simp_rw [pairedResiduePhase_eq_units q₁ q₂ c₁ c₂ _ _ hc₁ hc₂ h]
  have hp := sum_product V₁ V₂ (fun p : ℕ × ℕ ↦ β₁ p.1 * star (β₂ p.2) *
    ∑ u : (ZMod (Nat.lcm q₁ q₂))ˣ, if
      (p.1 : ZMod q₁) = (c₁ : ZMod q₁) * (ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) (↑u⁻¹ : ZMod (Nat.lcm q₁ q₂)) ∧
      (p.2 : ZMod q₂) = (c₂ : ZMod q₂) * (ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) (↑u⁻¹ : ZMod (Nat.lcm q₁ q₂)) then
      ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) * (u : ZMod (Nat.lcm q₁ q₂))) else 0)
  rw [← hp]
  simp only [mul_sum]
  rw [sum_comm]
  unfold completedRootPair
  apply sum_congr (by ext u; simp)
  intro u hu
  rw [sum_product]
  exact weighted_paired_gate _ _ _ _ _ _ _ _ _

/-- The original two-root Poisson frequency is a complete finite Kloosterman
sum, with both actual short Fourier columns and the original long cutoff. -/
theorem productRootFrequency_short_completion (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (V₁ V₂ : Finset ℕ)
    (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    (∑ v₁ ∈ V₁, ∑ v₂ ∈ V₂, β₁ v₁ * star (β₂ v₂) * productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ h) =
      (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) * (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) *
        ((q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ m₁ : ZMod q₁, ∑ m₂ : ZMod q₂,
          shortFourierCoefficient V₁ β₁ q₁ m₁ * shortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ m₂ *
            Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
              (completedRootPairFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂))) := by
  simp_rw [productRootFrequency_eq_residue_phase M q₁ q₂ c₁ c₂ _ _ hc₁ hc₂ h]
  rw [← completedRootPair_eq_kloosterman, ← pairedResiduePhase_weighted q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ h]
  simp only [mul_sum]
  apply sum_congr rfl
  intro v₁ hv₁
  apply sum_congr rfl
  intro v₂ hv₂
  ring

end

end Erdos287.PairPrimeMoment
