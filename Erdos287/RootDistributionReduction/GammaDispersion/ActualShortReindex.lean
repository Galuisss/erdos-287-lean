import Erdos287.RootDistributionReduction.GammaDispersion.ShortReindex
import Erdos287.RootDistributionReduction.GammaDispersion.Frequencies

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

theorem finite_root_pair_columns {ι γ : Type*} [Fintype ι] [AddCommMonoid γ]
    (V : Finset ℕ) (F : ι → ι → ℕ → ℕ → γ) :
    (∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V, F i z m n) =
      ∑ m ∈ V, ∑ n ∈ V, ∑ i, ∑ z, F i z m n := by
  calc
    _ = ∑ i, ∑ m ∈ V, ∑ z, ∑ n ∈ V, F i z m n := by
      apply sum_congr rfl
      intro i hi
      exact sum_comm
    _ = ∑ m ∈ V, ∑ i, ∑ z, ∑ n ∈ V, F i z m n := sum_comm
    _ = ∑ m ∈ V, ∑ i, ∑ n ∈ V, ∑ z, F i z m n := by
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro i hi
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      exact sum_comm

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

def actualPairCarrierSquareKernel (short : ℕ) (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (β : ℕ → ℂ) (m n : ℕ) (h : ℤ) : ℂ :=
  ∑ i : ActualDensityRoot A e N S T short, ∑ z : ActualDensityRoot A e N S T short,
    (actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z)) *
      (β m * star (β n) * pairDispersionFrequency (true, true)
        (pairProductSchwartz rPhi r hM w L R w L R m n)
        (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z) m n h)

theorem actualPairCarrierTermFrequency_eq_square_columns (short : ℕ) (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      (true, true) P hN f rPhi r hM w L R V β h =
      ∑ m ∈ V, ∑ n ∈ V, actualPairCarrierSquareKernel (A := A) (e := e) (S := S) (T := T)
        short P hN f rPhi r hM w L R β m n h := by
  unfold actualPairCarrierTermFrequency productWindowPairTermFrequency actualPairCarrierSquareKernel
  simp only [mul_sum]
  exact finite_root_pair_columns V _

theorem actualPairCarrierSquareKernel_zero (short : ℕ) (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (β : ℕ → ℂ) (m n : ℕ)
    (hmn : ¬ m ≡ n [MOD short]) (h : ℤ) :
    actualPairCarrierSquareKernel (A := A) (e := e) (S := S) (T := T)
      short P hN f rPhi r hM w L R β m n h = 0 := by
  unfold actualPairCarrierSquareKernel
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro z hz
  rw [actualPairSquareFrequency_zero_of_not_short_modEq i z _ m n hmn h, mul_zero, mul_zero]

/-- The original progression-square sector n<m is an exact divisor sum in
s=(m-n)/t, with the real pair carrier, both roots, gamma, beta and Phi untouched. -/
theorem actualPairCarrierSquare_ordered_short_reindex (C V : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (β : ℕ → ℂ) (h : ℤ) :
    (∑ short ∈ C, ∑ m ∈ V, ∑ n ∈ V with n < m,
      actualPairCarrierSquareKernel (A := A) (e := e) (S := S) (T := T)
        short P hN f rPhi r hM w L R β m n h) =
      ∑ m ∈ V, ∑ n ∈ V with n < m, ∑ t ∈ (m - n).divisors,
        if (m - n) / t ∈ C then actualPairCarrierSquareKernel (A := A) (e := e) (S := S) (T := T)
          ((m - n) / t) P hN f rPhi r hM w L R β m n h else 0 := by
  apply ordered_short_matrix_reindex
  intro short hs m hm n hn hmn
  exact actualPairCarrierSquareKernel_zero short P hN f rPhi r hM w L R β m n hmn h

end

end Erdos287.PairPrimeMoment
