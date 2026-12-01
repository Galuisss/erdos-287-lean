import Erdos287.RootDistributionReduction.PrefixZeroMode.RootRatio

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

def rootRatioClass (g c₁ c₂ : ℕ) (hc₁ : c₁.Coprime g) (hc₂ : c₂.Coprime g) : (ZMod g)ˣ :=
  ZMod.unitOfCoprime c₁ hc₁ * (ZMod.unitOfCoprime c₂ hc₂)⁻¹

theorem rootRatioClass_iff_cross (g c₁ c₂ m n : ℕ) (hc₁ : c₁.Coprime g) (hc₂ : c₂.Coprime g) :
    ((m : ZMod g) = (rootRatioClass g c₁ c₂ hc₁ hc₂ : ZMod g) * n) ↔
      c₁ * n ≡ c₂ * m [MOD g] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_mul]
  let a := ZMod.unitOfCoprime c₁ hc₁
  let b := ZMod.unitOfCoprime c₂ hc₂
  change (m : ZMod g) = ((a * b⁻¹ : (ZMod g)ˣ) : ZMod g) * n ↔ _
  simp only [Units.val_mul]
  have he : (a : ZMod g) * (b⁻¹ : (ZMod g)ˣ) * n =
      ((a : ZMod g) * n) * (b⁻¹ : (ZMod g)ˣ) := by ring
  rw [he, Units.eq_mul_inv_iff_mul_eq]
  simp only [a, b, ZMod.coe_unitOfCoprime]
  exact ⟨fun h ↦ by simpa only [mul_comm] using h.symm,
    fun h ↦ by simpa only [mul_comm] using h.symm⟩

theorem inverse_compatibility_iff_cross (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (hm : m.Coprime q₁) (hn : n.Coprime q₂) :
    (longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]) ↔
      c₁ * n ≡ c₂ * m [MOD Nat.gcd q₁ q₂] := by
  let a := longInverseResidue q₁ c₁ m
  let b := longInverseResidue q₂ c₂ n
  have h₁ : a * m ≡ c₁ [MOD Nat.gcd q₁ q₂] :=
    (longInverseResidue_spec q₁ c₁ m hc₁ hm).of_dvd (Nat.gcd_dvd_left q₁ q₂)
  have h₂ : b * n ≡ c₂ [MOD Nat.gcd q₁ q₂] :=
    (longInverseResidue_spec q₂ c₂ n hc₂ hn).of_dvd (Nat.gcd_dvd_right q₁ q₂)
  constructor
  · intro hab
    calc
      c₁ * n ≡ (a * m) * n [MOD Nat.gcd q₁ q₂] := (h₁.mul_right n).symm
      _ ≡ (b * n) * m [MOD Nat.gcd q₁ q₂] := by
        convert hab.mul_right (m * n) using 1 <;> ring
      _ ≡ c₂ * m [MOD Nat.gcd q₁ q₂] := h₂.mul_right m
  · intro hcross
    have hmul : a * (m * n) ≡ b * (m * n) [MOD Nat.gcd q₁ q₂] := by
      calc
        _ ≡ c₁ * n [MOD Nat.gcd q₁ q₂] := by simpa only [mul_assoc] using h₁.mul_right n
        _ ≡ c₂ * m [MOD Nat.gcd q₁ q₂] := hcross
        _ ≡ b * (m * n) [MOD Nat.gcd q₁ q₂] := by
          convert (h₂.mul_right m).symm using 1 <;> ring
    exact Nat.ModEq.cancel_right_of_coprime
      (((hm.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)).mul_left
        (hn.of_dvd_right (Nat.gcd_dvd_right q₁ q₂))).symm) hmul

def coprimeCoefficient (q : ℕ) (β : ℕ → ℂ) (n : ℕ) : ℂ := if n.Coprime q then β n else 0

theorem coprimeMass_coprimeCoefficient (V : Finset ℕ) (β : ℕ → ℂ) {g q : ℕ} (hg : g ∣ q) :
    coprimeMass V (coprimeCoefficient q β) g = coprimeMass V β q := by
  apply sum_congr rfl
  intro n hn
  by_cases hc : n.Coprime q
  · simp only [coprimeCoefficient, ite_eq_left hc, ite_eq_left (hc.of_dvd_right hg)]
  · simp [coprimeCoefficient, hc]

theorem ratioSum_canonical_root (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    ratioSum V₁ V₂ (coprimeCoefficient q₁ β₁) (coprimeCoefficient q₂ β₂) (Nat.gcd q₁ q₂)
      (rootRatioClass (Nat.gcd q₁ q₂) c₁ c₂
        (hc₁.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)) (hc₂.of_dvd_right (Nat.gcd_dvd_right q₁ q₂))) =
      ∑ m ∈ V₁, ∑ n ∈ V₂,
        if m.Coprime q₁ ∧ n.Coprime q₂ ∧
          longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]
        then β₁ m * β₂ n else 0 := by
  unfold ratioSum
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases h₁ : m.Coprime q₁ <;> by_cases h₂ : n.Coprime q₂
  · have hg := (h₁.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)).mul_left
      (h₂.of_dvd_right (Nat.gcd_dvd_right q₁ q₂))
    have hi := (inverse_compatibility_iff_cross q₁ q₂ c₁ c₂ m n hc₁ hc₂ h₁ h₂).trans
      (rootRatioClass_iff_cross (Nat.gcd q₁ q₂) c₁ c₂ m n
        (hc₁.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)) (hc₂.of_dvd_right (Nat.gcd_dvd_right q₁ q₂))).symm
    have hgate : ((m * n).Coprime (Nat.gcd q₁ q₂) ∧
        (m : ZMod (Nat.gcd q₁ q₂)) = (rootRatioClass (Nat.gcd q₁ q₂) c₁ c₂
          (hc₁.of_dvd_right (Nat.gcd_dvd_left q₁ q₂))
          (hc₂.of_dvd_right (Nat.gcd_dvd_right q₁ q₂)) : ZMod (Nat.gcd q₁ q₂)) * n) ↔
        m.Coprime q₁ ∧ n.Coprime q₂ ∧
          longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂] := by
      constructor
      · intro h
        exact ⟨h₁, h₂, hi.mpr h.2⟩
      · intro h
        exact ⟨hg, hi.mp h.2.2⟩
    simp only [coprimeCoefficient, ite_eq_left h₁, ite_eq_left h₂, hgate]
  · simp [coprimeCoefficient, h₁, h₂]
  · simp [coprimeCoefficient, h₁, h₂]
  · simp [coprimeCoefficient, h₁, h₂]

/-- The original zero-frequency completion is the actual B2 ratio error, with both full unit masks. -/
theorem unitCompletedRootPair_zero_ratioError (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0 =
      ratioError V₁ V₂ (coprimeCoefficient q₁ β₁) (coprimeCoefficient q₂ (fun n ↦ star (β₂ n)))
        (Nat.gcd q₁ q₂) (rootRatioClass (Nat.gcd q₁ q₂) c₁ c₂
          (hc₁.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)) (hc₂.of_dvd_right (Nat.gcd_dvd_right q₁ q₂))) := by
  rw [ratioError, ratioSum_canonical_root q₁ q₂ c₁ c₂ hc₁ hc₂,
    coprimeMass_coprimeCoefficient V₁ β₁ (Nat.gcd_dvd_left q₁ q₂),
    coprimeMass_coprimeCoefficient V₂ (fun n ↦ star (β₂ n)) (Nat.gcd_dvd_right q₁ q₂)]
  exact unitCompletedRootPair_zero_inverse_ratio q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂

end

end Erdos287.PairPrimeMoment
