import Erdos287.ClassicalDI.SharedShort.FirstCauchy
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.FiniteCauchy

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

/-- Original two-factor WF row with its full root coefficient and original pair guard. -/
def actualWFRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ) (S U T V : Finset ℕ)
    (alpha : ℕ → ℂ) (beta : ℕ → ℕ → ℂ) : ℂ :=
  ∑ s ∈ S, squarefreeArithmeticFactor g s * ∑ u ∈ U, alpha u *
    actualPairCarrierUnitShortRow (A := A) (e := e) (S := P.image Prod.snd) (T := T) (short := s)
      P hN (coprimeWFFactor f s) V (beta u) u

theorem actualWFRow_cauchy {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ) (S U T V : Finset ℕ)
    (alpha : ℕ → ℂ) (beta : ℕ → ℕ → ℂ) :
    ‖actualWFRow A e N hN P f g S U T V alpha beta‖ ^ 2 ≤
      ((S.card : ℝ) * U.card) * ∑ s ∈ S, ∑ u ∈ U,
        (‖squarefreeArithmeticFactor g s‖ ^ 2 * ‖alpha u‖ ^ 2) *
          ‖actualPairCarrierUnitShortRow (A := A) (e := e) (S := P.image Prod.snd) (T := T) (short := s)
            P hN (coprimeWFFactor f s) V (beta u) u‖ ^ 2 := by
  have he := finite_product_cauchy S U (fun s u : ℕ => squarefreeArithmeticFactor g s * alpha u *
    actualPairCarrierUnitShortRow (A := A) (e := e) (S := P.image Prod.snd) (T := T) (short := s)
      P hN (coprimeWFFactor f s) V (beta u) u)
  simpa only [actualWFRow, mul_sum, norm_mul, mul_pow, mul_assoc] using he

theorem actualWFRow_window_cauchy {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ) (S U T V : Finset ℕ)
    (alpha beta : ℕ → ℂ) (r Y : ℕ) {M : ℝ} (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ))
    (w L R : ℝ) (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4) :
    ‖actualWFRow A e N hN P f g S U T V alpha
      (fun u => smoothProductWindowCoefficient r w L R u beta)‖ ^ 2 ≤
      (∑ s ∈ S, ‖squarefreeArithmeticFactor g s‖ ^ 2) * (∑ u ∈ U, ‖alpha u‖ ^ 2) *
        ∑ s ∈ S, (actualPairCarrierUnitCutoff (A := A) (e := e) (S := P.image Prod.snd) (T := T) (short := s)
          P hN (coprimeWFFactor f s) DICutoff.order r Y M w L R V beta).re := by
  apply (finite_column_cauchy S (fun s => squarefreeArithmeticFactor g s) _).trans
  have hinner (s : ℕ) :
      ‖∑ u ∈ U, alpha u * actualPairCarrierUnitShortRow
        (A := A) (e := e) (S := P.image Prod.snd) (T := T) (short := s)
        P hN (coprimeWFFactor f s) V (smoothProductWindowCoefficient r w L R u beta) u‖ ^ 2 ≤
      (∑ u ∈ U, ‖alpha u‖ ^ 2) *
        (actualPairCarrierUnitCutoff (A := A) (e := e) (S := P.image Prod.snd) (T := T) (short := s)
          P hN (coprimeWFFactor f s) DICutoff.order r Y M w L R V beta).re :=
    actualPairCarrierUnitRow_first_cauchy P hN (coprimeWFFactor f s) r Y hM hY w L R V U beta alpha hU
  calc
    _ ≤ (∑ s ∈ S, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
        ∑ s ∈ S, (∑ u ∈ U, ‖alpha u‖ ^ 2) *
          (actualPairCarrierUnitCutoff (A := A) (e := e) (S := P.image Prod.snd) (T := T) (short := s)
            P hN (coprimeWFFactor f s) DICutoff.order r Y M w L R V beta).re := by
      apply mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => hinner s)
      exact sum_nonneg fun s hs => sq_nonneg ‖squarefreeArithmeticFactor g s‖
    _ = _ := by rw [← mul_sum]; ring


end
end Erdos287.ClassicalDI.SharedShort
