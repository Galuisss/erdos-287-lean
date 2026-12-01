import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.SquarePhase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

variable {ι : Type*} [Fintype ι] (q : ι → ℕ) [∀ i, NeZero (q i)]
  (c : ι → ℕ) (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)

def finiteUnitCarrierMaskedSquareFrequency (mask : ℕ → ℕ → Prop) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (h : ℤ) : ℂ :=
  ∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V, if mask m n then
    β m * star (β n) * pairDispersionFrequency (true, true) (ψ m n) (q i) (q z) (c i) (c z) m n h else 0

def finiteUnitCarrierReciprocalFrequency (mask : ℕ → ℕ → Prop) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (phase : ι → ι → ℕ → ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V, if mask m n then
    β m * star (β n) * ((Nat.lcm (q i) (q z) : ℂ)⁻¹ * (𝓕 (ψ m n))
      ((h : ℝ) / (Nat.lcm (q i) (q z) : ℝ)) * phase i z m n) else 0

theorem finiteUnitCarrierMaskedSquareFrequency_reciprocal
    (hc : ∀ i, (c i).Coprime (q i)) (mask : ℕ → ℕ → Prop) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (phase : ι → ι → ℕ → ℕ → ℂ) (h : ℤ)
    (hphase : ∀ i z, ∀ m ∈ V, ∀ n ∈ V, m.Coprime n →
      C i * star (C z) * pairedCRTPhase (q i) (q z) (c i) (c z) m n h = C i * star (C z) * phase i z m n)
    (hzero : ∀ i z m n, ¬m.Coprime n → phase i z m n = 0) :
    finiteUnitCarrierMaskedSquareFrequency q c C V β mask ψ h =
    finiteUnitCarrierReciprocalFrequency q C V β mask ψ phase h +
    finiteUnitCarrierMaskedSquareFrequency q c C V β (fun m n ↦ mask m n ∧ ¬m.Coprime n) ψ h := by
  unfold finiteUnitCarrierMaskedSquareFrequency finiteUnitCarrierReciprocalFrequency
  simp only [← sum_add_distrib, ← mul_add, mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases hmask : mask m n
  · by_cases hmn : m.Coprime n
    · have hbad : ¬(mask m n ∧ ¬m.Coprime n) := fun hx ↦ hx.2 hmn
      simp only [ite_eq_left hmask, ite_eq_right hbad, mul_zero, add_zero]
      rw [pairSquareFrequency_eq_crt _ _ _ _ _ _ _ (hc i) (hc z)]
      calc
        _ = (β m * star (β n) * ((Nat.lcm (q i) (q z) : ℂ)⁻¹ *
            (𝓕 (ψ m n)) ((h : ℝ) / (Nat.lcm (q i) (q z) : ℝ)))) *
            (C i * star (C z) * pairedCRTPhase (q i) (q z) (c i) (c z) m n h) := by ring
        _ = _ := by
          rw [hphase i z m hm n hn hmn]
          ring
    · have hbad : mask m n ∧ ¬m.Coprime n := And.intro hmask hmn
      simp only [ite_eq_left hmask, ite_eq_left hbad, hzero i z m n hmn, mul_zero, zero_add]
  · have hbad : ¬(mask m n ∧ ¬m.Coprime n) := fun hx ↦ hmask hx.1
    simp only [ite_eq_right hmask, ite_eq_right hbad, mul_zero, add_zero]

theorem finiteUnitCarrierTermFrequency_eq_masked_square (ψ : 𝓢(ℝ, ℂ)) (h : ℤ) :
    finiteUnitCarrierTermFrequency q c C V β (true, true) ψ h =
      finiteUnitCarrierMaskedSquareFrequency q c C V β (fun _ _ ↦ True) (fun _ _ ↦ ψ) h := by
  simp only [finiteUnitCarrierTermFrequency, finiteUnitCarrierMaskedSquareFrequency, ite_true]

end

end Erdos287.PairPrimeMoment
