import Erdos287.RootDistributionReduction.GammaDispersion.SquareDecomposition
import Erdos287.RootDistributionReduction.GammaDispersion.ShortReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap

attribute [local instance] lcmNeZero

theorem finite_pair_divisor_fibres {ι : Type*} [Fintype ι]
    (G : ι → ι → ℕ) (K : ι → ι → ℂ) (j : ℕ) (hj : j ≠ 0)
    (hK : ∀ i z, ¬ G i z ∣ j → K i z = 0) :
    (∑ i, ∑ z, K i z) = ∑ g ∈ j.divisors, ∑ i, ∑ z, if G i z = g then K i z else 0 := by
  have he (i z : ι) : K i z = ∑ g ∈ j.divisors, if G i z = g then K i z else 0 := by
    rw [sum_ite_eq]
    by_cases hd : G i z ∣ j
    · rw [ite_eq_left (Nat.mem_divisors.mpr ⟨hd, hj⟩)]
    · rw [ite_eq_right (fun h ↦ hd (Nat.dvd_of_mem_divisors h)), hK i z hd]
  conv_lhs => arg 2; ext i; arg 2; ext z; rw [he i z]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualMainPrimitiveLeft (i z : ActualDensityRoot A e N S T short) : ℕ :=
  actualDensityWFModulus i / Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z)

def actualMainPrimitiveRight (i z : ActualDensityRoot A e N S T short) : ℕ :=
  actualDensityWFModulus z / Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z)

theorem actualMainPrimitive_coprime (i z : ActualDensityRoot A e N S T short) :
    (actualMainPrimitiveLeft i z).Coprime (actualMainPrimitiveRight i z) := by
  have hi : 0 < actualDensityWFModulus i := (actualDensityLabel_good i.1).2.2.2.1
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (actualDensityWFModulus z) hi)

theorem actualMainPrimitive_moduli (i z : ActualDensityRoot A e N S T short) :
    actualDensityWFModulus i = Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z) * actualMainPrimitiveLeft i z ∧
      actualDensityWFModulus z = Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z) * actualMainPrimitiveRight i z := by
  exact ⟨(Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm, (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm⟩

theorem actualMainPrimitive_lcm (i z : ActualDensityRoot A e N S T short) :
    Nat.lcm (actualDensityWFModulus i) (actualDensityWFModulus z) =
      Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z) *
        (actualMainPrimitiveLeft i z * actualMainPrimitiveRight i z) := by
  let g := Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z)
  have hd := actualMainPrimitive_moduli i z
  calc
    _ = Nat.lcm (g * actualMainPrimitiveLeft i z) (g * actualMainPrimitiveRight i z) := by
      rw [← hd.1, ← hd.2]
    _ = g * Nat.lcm (actualMainPrimitiveLeft i z) (actualMainPrimitiveRight i z) := Nat.lcm_mul_left _ _ _
    _ = _ := by rw [(actualMainPrimitive_coprime i z).lcm_eq_mul]

theorem actualPairSquareFrequency_zero_of_not_main_modEq (i z : ActualDensityRoot A e N S T short)
    (ψ : 𝓢(ℝ, ℂ)) (m n : ℕ)
    (hmn : ¬ m ≡ n [MOD Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z)]) (h : ℤ) :
    pairDispersionFrequency (true, true) ψ (actualDensityModulus i) (actualDensityModulus z)
      (actualDensityResidue i) (actualDensityResidue z) m n h = 0 := by
  rw [pairSquareFrequency_eq_crt _ _ _ _ _ _ _ (actualDensityResidue_coprime i) (actualDensityResidue_coprime z)]
  unfold pairedCRTPhase
  split_ifs with hunits hcompat
  · exact (hmn (actualInverseCompatibility_implies_wf_modEq i z m n hunits.1 hunits.2 hcompat)).elim
  all_goals exact mul_zero _

theorem actualPairSquareNonzero_zero_of_not_main_modEq (i z : ActualDensityRoot A e N S T short)
    (ψ : 𝓢(ℝ, ℂ)) (m n : ℕ)
    (hmn : ¬ m ≡ n [MOD Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z)]) :
    periodicSchwartzNonzero ψ (Nat.lcm (actualDensityModulus i) (actualDensityModulus z))
      (pairDispersionResidue (true, true) (actualDensityModulus i) (actualDensityModulus z)
        (actualDensityResidue i) (actualDensityResidue z) m n) = 0 := by
  unfold periodicSchwartzNonzero
  calc
    _ = ∑' h : ℤ, (0 : ℂ) := by
      apply tsum_congr
      intro h
      by_cases hh : h = 0
      · exact ite_eq_left hh
      · rw [ite_eq_right hh]
        exact actualPairSquareFrequency_zero_of_not_main_modEq i z ψ m n hmn h
    _ = 0 := tsum_zero

theorem actualGammaSquareColumn_ordered_main_gcd
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L₀ R₀ : ℕ) (P : Finset (ℕ × ℕ))
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (m n : ℕ) (hnm : n < m) :
    actualGammaSquareColumnNonzero A e hN L₀ R₀ P rPhi r hM w L R m n =
      ∑ t ∈ (m - n).divisors, ∑ i : GammaDensityRoot A e hN, ∑ z : GammaDensityRoot A e hN,
        if Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z) = (m - n) / t then
          actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L₀ R₀) i *
            star (actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L₀ R₀) z) *
              periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
                (Nat.lcm (actualDensityModulus i) (actualDensityModulus z))
                (pairDispersionResidue (true, true) (actualDensityModulus i) (actualDensityModulus z)
                  (actualDensityResidue i) (actualDensityResidue z) m n) else 0 := by
  let G := fun i z : GammaDensityRoot A e hN ↦ Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z)
  let K := fun i z : GammaDensityRoot A e hN ↦
    actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L₀ R₀) i *
      star (actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L₀ R₀) z) *
        periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
          (Nat.lcm (actualDensityModulus i) (actualDensityModulus z))
          (pairDispersionResidue (true, true) (actualDensityModulus i) (actualDensityModulus z)
            (actualDensityResidue i) (actualDensityResidue z) m n)
  have hj : m - n ≠ 0 := (Nat.sub_pos_of_lt hnm).ne'
  have hh := finite_pair_divisor_fibres G K (m - n) hj (fun i z hdiv ↦ by
    have hmod : ¬ m ≡ n [MOD G i z] := fun h ↦ hdiv ((Nat.modEq_iff_dvd' hnm.le).mp h.symm)
    dsimp only [K]
    rw [actualPairSquareNonzero_zero_of_not_main_modEq i z _ m n hmod, mul_zero])
  rw [divisor_quotient_sum (m - n) hj] at hh
  exact hh

end

end Erdos287.PairPrimeMoment
