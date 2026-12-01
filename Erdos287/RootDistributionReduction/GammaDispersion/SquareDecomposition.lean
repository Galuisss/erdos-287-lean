import Erdos287.RootDistributionReduction.GammaDispersion.MixedGlobal
import Erdos287.RootDistributionReduction.GammaDispersion.MixedActualData

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap

attribute [local instance] lcmNeZero

theorem finite_root_pair_nonzero_columns {ι : Type*} [Fintype ι]
    (q c : ι → ℕ) [∀ i, NeZero (q i)] (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (mode : Bool × Bool) :
    (∑' h : ℤ, if h = 0 then 0 else
      ∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V,
        β m * star (β n) * pairDispersionFrequency mode (ψ m n) (q i) (q z) (c i) (c z) m n h) =
      ∑ m ∈ V, ∑ n ∈ V, β m * star (β n) *
        ∑ i, ∑ z, C i * star (C z) * periodicSchwartzNonzero (ψ m n) (Nat.lcm (q i) (q z))
          (pairDispersionResidue mode (q i) (q z) (c i) (c z) m n) := by
  let I : Finset (ι × (ι × (ℕ × ℕ))) := univ ×ˢ (univ ×ˢ (V ×ˢ V))
  let a := fun p : ι × (ι × (ℕ × ℕ)) ↦ (C p.1 * star (C p.2.1)) * (β p.2.2.1 * star (β p.2.2.2))
  let K := fun (p : ι × (ι × (ℕ × ℕ))) (h : ℤ) ↦
    pairDispersionFrequency mode (ψ p.2.2.1 p.2.2.2)
      (q p.1) (q p.2.1) (c p.1) (c p.2.1) p.2.2.1 p.2.2.2 h
  have he (h : ℤ) : (∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V,
      β m * star (β n) * pairDispersionFrequency mode (ψ m n) (q i) (q z) (c i) (c z) m n h) =
      ∑ p ∈ I, a p * K p h := by
    simp only [I, a, K, sum_product, mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    ring
  simp_rw [he]
  rw [nonzero_tsum_finset_weighted I a K (fun p hp ↦ pairDispersionFrequency_summable _ _ _ _ _ _ _ _)]
  simp only [I, a, K, sum_product]
  change (∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V, (C i * star (C z)) * (β m * star (β n)) *
    periodicSchwartzNonzero (ψ m n) (Nat.lcm (q i) (q z))
      (pairDispersionResidue mode (q i) (q z) (c i) (c z) m n)) = _
  rw [finite_root_pair_columns V (fun i z m n ↦ (C i * star (C z)) * (β m * star (β n)) *
    periodicSchwartzNonzero (ψ m n) (Nat.lcm (q i) (q z))
      (pairDispersionResidue mode (q i) (q z) (c i) (c z) m n))]
  simp only [mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  ring

theorem finite_matrix_diagonal_off (V : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ m ∈ V, ∑ n ∈ V, F m n) =
      (∑ m ∈ V, F m m) + ∑ m ∈ V, ∑ n ∈ V, if m = n then 0 else F m n := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  calc
    _ = ∑ n ∈ V, ((if m = n then F m m else 0) + (if m = n then 0 else F m n)) := by
      apply sum_congr rfl
      intro n hn
      by_cases he : m = n
      · subst n
        simp only [ite_true, add_zero]
      · simp only [he, ite_false, zero_add]
    _ = (∑ n ∈ V, if m = n then F m m else 0) + ∑ n ∈ V, if m = n then 0 else F m n := sum_add_distrib
    _ = _ := by simp only [sum_ite_eq, hm, ite_true]

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L₀ R₀ : ℕ) (P : Finset (ℕ × ℕ))

def actualGammaSquareColumnNonzero (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (m n : ℕ) : ℂ :=
  ∑ i : GammaDensityRoot A e hN, ∑ z : GammaDensityRoot A e hN,
    actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L₀ R₀) i *
      star (actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L₀ R₀) z) *
        periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
          (Nat.lcm (actualDensityModulus i) (actualDensityModulus z))
          (pairDispersionResidue (true, true) (actualDensityModulus i) (actualDensityModulus z)
            (actualDensityResidue i) (actualDensityResidue z) m n)

def actualGammaPairSquareDiagonal (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ V, β m * star (β m) * actualGammaSquareColumnNonzero A e hN L₀ R₀ P rPhi r hM w L R m m

def actualGammaPairSquareOffDiagonal (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ V, ∑ n ∈ V, if m = n then 0 else
    β m * star (β n) * actualGammaSquareColumnNonzero A e hN L₀ R₀ P rPhi r hM w L R m n

theorem actualGammaPairSquare_nonzero_diagonal_off (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) :
    actualGammaPairCarrierTermNonzero A e hN L₀ R₀ P (true, true) rPhi r hM w L R V β =
      actualGammaPairSquareDiagonal A e hN L₀ R₀ P rPhi r hM w L R V β +
        actualGammaPairSquareOffDiagonal A e hN L₀ R₀ P rPhi r hM w L R V β := by
  have hh := finite_root_pair_nonzero_columns (fun i : GammaDensityRoot A e hN ↦ actualDensityModulus i)
    (fun i ↦ actualDensityResidue i) (fun i ↦ actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L₀ R₀) i)
    V β (fun m n ↦ pairProductSchwartz rPhi r hM w L R w L R m n) (true, true)
  change actualGammaPairCarrierTermNonzero A e hN L₀ R₀ P (true, true) rPhi r hM w L R V β =
    ∑ m ∈ V, ∑ n ∈ V, β m * star (β n) * actualGammaSquareColumnNonzero A e hN L₀ R₀ P rPhi r hM w L R m n at hh
  rw [hh, finite_matrix_diagonal_off]
  rfl

end

end Erdos287.PairPrimeMoment
