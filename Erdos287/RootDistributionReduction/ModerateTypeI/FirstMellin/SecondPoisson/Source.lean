import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Unit
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Full

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

/-- The original squared kernel, including its exact unit mask. -/
def typeISecondCellCount (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (w : ℤ) : ℂ :=
  if (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
    g ((c : ℝ) / C) * ∑' n : ℤ, typeISecondNativeKernel c v u w n * ψ ((n : ℝ) / D)
  else 0

theorem typeISecondCellCount_eq (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (w : ℤ) :
    typeISecondCellCount ψ g D C u v c w = DIPoisson.cellCount ψ g D C u v c w := by
  classical
  by_cases hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c)
  · simp only [typeISecondCellCount, DIPoisson.cellCount, ite_eq_left hu]
    congr 1
    apply tsum_congr
    intro n
    rw [typeISecondNativeKernel_unit c v u hu]
    simp only [Kloosterman.reciprocalPhase, Int.cast_natCast, ZMod.natCast_zmod_val,
      ite_mul, zero_mul]
    by_cases hn : IsUnit (n : ZMod (DIPoisson.cellModulus v c))
    · simp only [ite_eq_left hn]
    · simp only [ite_eq_right hn]
  · simp only [typeISecondCellCount, DIPoisson.cellCount, ite_eq_right hu]

/-- All c in the supplied block are retained; the arithmetic condition is u coprime to v*c. -/
def typeISecondSource (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u : ℕ+)
    (V : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℤ → ℂ) : ℂ :=
  ∑ v ∈ V, ∑ w ∈ W, B v w * ∑ c ∈ Cs, typeISecondCellCount ψ g D C u v c w

theorem typeISecondSource_eq_blockCount (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u : ℕ+)
    (V : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℤ → ℂ) :
    typeISecondSource ψ g D C u V W Cs B =
      DIPoisson.blockCount ψ g D C {u} V W Cs (fun _ v w ↦ B v w) := by
  classical
  simp only [typeISecondSource, DIPoisson.blockCount, DIPoisson.blockCells,
    sum_product, sum_singleton, typeISecondCellCount_eq, mul_sum]

theorem typeISecondSource_poisson (ψ g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (u : ℕ+) (V : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℤ → ℂ) :
    typeISecondSource ψ g D C u V W Cs B = ∑' h : ℤ,
      DIPoisson.blockFrequency ψ g D C {u} V W Cs (fun _ v w ↦ B v w) h := by
  rw [typeISecondSource_eq_blockCount, DIPoisson.blockCount_poisson ψ g hD]

theorem typeISecondSource_sub_zero (ψ g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (u : ℕ+) (V : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℤ → ℂ) :
    typeISecondSource ψ g D C u V W Cs B -
        DIPoisson.blockFrequency ψ g D C {u} V W Cs (fun _ v w ↦ B v w) 0 =
      ∑' h : ℤ, DIPoisson.blockNonzero ψ g D C {u} V W Cs (fun _ v w ↦ B v w) h := by
  rw [typeISecondSource_eq_blockCount, DIPoisson.blockCount_sub_zero ψ g hD]

/-- The coefficient is exactly the original WF fibre coefficient. -/
def typeISecondNativeB (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (v : ℕ+) (w : ℤ) : ℂ :=
  typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w

theorem typeISecondNativeSource_poisson (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    (ψ g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ) (u : ℕ+)
    (V : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+) :
    typeISecondSource ψ g D C u V W Cs
        (typeISecondNativeB f d R₀ H₀ ξ R H F α β A) =
      ∑' h : ℤ, DIPoisson.blockFrequency ψ g D C {u} V W Cs
        (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w) h :=
  typeISecondSource_poisson ψ g hD C u V W Cs _

attribute [local irreducible] sieveDimension M26

theorem typeIFirstNativeFixedLevel_eq_gamma {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux : ℕ) :
    typeIFirstNativeFixedLevel A e aux =
      A.primeSlopes (e (.inl 1)) * gammaAuxModulus A e aux := by
  unfold typeIFirstNativeFixedLevel gammaAuxModulus combinedBVModulus
  dsimp only
  ring

def typeISecondGammaUnit {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) : ℕ+ :=
  ⟨typeIFirstNativeFixedLevel A e aux.val, by
    rw [typeIFirstNativeFixedLevel_eq_gamma]
    exact Nat.mul_pos (A.primeSlopes_pos _) (NeZero.pos
      (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux))⟩

theorem actualPoissonScaledPair_second_coprime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) (d c r₁ r₂ : ℕ)
    (h₁ : actualPoissonLabelGood A e N (d * c) aux.val (d * r₁))
    (h₂ : actualPoissonLabelGood A e N (d * c) aux.val (d * r₂)) :
    (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℕ).Coprime
      (d ^ 2 * r₁ * r₂ * c) :=
  actualPoissonScaledPair_native_coprime A e N d c aux.val r₁ r₂ h₁ h₂

theorem actualPoissonScaledLabel_second_iff {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) (d c r : ℕ)
    (hd : 0 < d) (hc : 0 < c) (hr : 0 < r) :
    actualPoissonLabelGood A e N (d * c) aux.val (d * r) ↔
      (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℕ).Coprime
        (d ^ 2 * r * c) := by
  constructor
  · intro h
    have hh := (actualPoissonLabelGood_main_coprime_typeIFirstLevel A e N _ _ _ h).symm
    change (typeIFirstNativeFixedLevel A e aux.val).Coprime (d ^ 2 * r * c)
    rwa [show (d * r) * (d * c) = d ^ 2 * r * c by ring] at hh
  · intro h
    have ha := combinedBV_auxiliary_data A e N hN
      (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux.val aux.property).2
    have hmain : (typeIFirstNativeFixedLevel A e aux.val).Coprime ((d * r) * (d * c)) := by
      change (typeIFirstNativeFixedLevel A e aux.val).Coprime (d ^ 2 * r * c) at h
      rwa [show (d * r) * (d * c) = d ^ 2 * r * c by ring]
    have hW : preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux.val ∣
        typeIFirstNativeFixedLevel A e aux.val := by
      refine ⟨A.primeSlopes (e (.inl 1)) * A.primeSlopes (e (.inl 0)), ?_⟩
      unfold typeIFirstNativeFixedLevel
      ring
    have hAj : A.primeSlopes (e (.inl 1)) ∣ typeIFirstNativeFixedLevel A e aux.val :=
      dvd_mul_right _ _
    exact ⟨ha.1, ha.2.1, ha.2.2, by positivity,
      (hmain.of_dvd_left hW).symm, hmain.of_dvd_left hAj⟩

theorem actualPoissonScaledPair_second_iff {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) (d c r₁ r₂ : ℕ)
    (hd : 0 < d) (hc : 0 < c) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (actualPoissonLabelGood A e N (d * c) aux.val (d * r₁) ∧
      actualPoissonLabelGood A e N (d * c) aux.val (d * r₂)) ↔
      (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℕ).Coprime
        (d ^ 2 * r₁ * r₂ * c) := by
  rw [actualPoissonScaledLabel_second_iff A e N hN auxBlock mainBlock aux d c r₁ hd hc hr₁,
    actualPoissonScaledLabel_second_iff A e N hN auxBlock mainBlock aux d c r₂ hd hc hr₂]
  simp only [Nat.coprime_mul_iff_right]
  tauto

end

end Erdos287.PairPrimeMoment
