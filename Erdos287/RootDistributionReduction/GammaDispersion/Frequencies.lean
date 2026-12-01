import Erdos287.RootDistributionReduction.GammaDispersion.Residues
import Erdos287.RootDistributionReduction.PrefixZeroMode.UnsplitGammaPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

def productWindowPairTermFrequency (mode : Bool × Bool) (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ m ∈ V₁, ∑ n ∈ V₂, β₁ m * star (β₂ n) *
    pairDispersionFrequency mode (pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n)
      q₁ q₂ c₁ c₂ m n h

theorem productWindowPairTermFrequency_summable (mode : Bool × Bool) (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    Summable (productWindowPairTermFrequency mode rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂
      q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂) := by
  apply summable_sum
  intro m hm
  apply summable_sum
  intro n hn
  exact (pairDispersionFrequency_summable mode
    (pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n) q₁ q₂ c₁ c₂ m n).mul_left _

theorem productWindowUnitPairFrequency_four_terms (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    productWindowUnitPairFrequency rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h =
      productWindowPairTermFrequency (true, true) rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h -
        productWindowPairTermFrequency (true, false) rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h -
        productWindowPairTermFrequency (false, true) rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h +
        productWindowPairTermFrequency (false, false) rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h := by
  unfold productWindowUnitPairFrequency productWindowPairTermFrequency
  simp_rw [unitDoubleSchwartzFrequency_four_terms _ q₁ q₂ c₁ c₂ _ _ hc₁ hc₂]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualPairCarrierTermFrequency (mode : Bool × Bool) (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i : ActualDensityRoot A e N S T short, ∑ z : ActualDensityRoot A e N S T short,
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      productWindowPairTermFrequency mode rPhi r hM w L R w L R
        (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z) V V β β h

theorem actualPairCarrierTermFrequency_summable (mode : Bool × Bool) (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mode P hN f rPhi r hM w L R V β) := by
  apply summable_sum
  intro i hi
  apply summable_sum
  intro z hz
  exact (productWindowPairTermFrequency_summable mode rPhi r hM w L R w L R
    (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z) V V β β).mul_left _

theorem actualPairCarrierUnitFrequency_four_terms (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    actualPairCarrierUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r hM w L R V β h =
      actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (true, true) P hN f rPhi r hM w L R V β h -
      actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (true, false) P hN f rPhi r hM w L R V β h -
      actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (false, true) P hN f rPhi r hM w L R V β h +
      actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (false, false) P hN f rPhi r hM w L R V β h := by
  unfold actualPairCarrierUnitFrequency actualPairCarrierTermFrequency
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  rw [productWindowUnitPairFrequency_four_terms rPhi r hM w L R w L R
    (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
    (actualDensityResidue_coprime i) (actualDensityResidue_coprime z)]
  ring

end

end Erdos287.PairPrimeMoment
