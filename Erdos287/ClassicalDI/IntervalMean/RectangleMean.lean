import Erdos287.ClassicalDI.IntervalMean.RectangleFourier
import Erdos287.ClassicalDI.IntervalMean.WeightedInverseMean

/-! The actual twisted complete Kloosterman rectangle, averaged over moduli with divisor weight. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false

def positiveTwistedColumn (q : ℕ+) (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod (q : ℕ)) : ℂ := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  exact twistedIntervalFourier A M t u

def positiveTwistedRectangle (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) : ℂ :=
  ∑ u ∈ modulusUnits q,
    positiveTwistedColumn q A M t (u : ZMod (q : ℕ)) *
      positiveTwistedColumn q B N t (↑u⁻¹ : ZMod (q : ℕ))

def twistFactor (t : ℝ) : ℝ := 1 + |t| * Real.log 2

theorem twistFactor_ge_one (t : ℝ) : 1 ≤ twistFactor t := by
  have h : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  unfold twistFactor
  linarith [mul_nonneg (abs_nonneg t) h]

theorem positive_column_length (q : ℕ+) (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod (q : ℕ)) :
    ‖positiveTwistedColumn q A M t u‖ ≤ M := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  exact twistedIntervalFourier_length A M t u

theorem positive_column_signed {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {A : ℤ} (hA : 0 < A)
    (M : ℕ) (t : ℝ) (u : (ZMod (q : ℕ))ˣ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ)) :
    ‖positiveTwistedColumn q A M t (u : ZMod (q : ℕ))‖ ≤
      twistFactor t * ((q : ℕ) : ℝ) / (((u : ZMod (q : ℕ)).valMinAbs.natAbs) : ℝ) := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  letI : Fact (1 < (q : ℕ)) := ⟨by omega⟩
  have ht : 0 ≤ twistFactor t := zero_le_one.trans (twistFactor_ge_one t)
  have h := twistedIntervalFourier_signed hA M t (u : ZMod (q : ℕ)) (Units.ne_zero u) hM
  exact h.trans (by
    change twistFactor t * min _ _ ≤ _
    have hm := mul_le_mul_of_nonneg_left (min_le_right (M : ℝ)
      (((q : ℕ) : ℝ) / (((u : ZMod (q : ℕ)).valMinAbs.natAbs) : ℝ))) ht
    simpa only [mul_div_assoc] using hm)

theorem twisted_rectangle_modulus_mean {K : ℕ} (hK : 0 < K) (S : Finset ℕ+)
    (hlo : ∀ q ∈ S, 2 ≤ (q : ℕ)) (hhi : ∀ q ∈ S, (q : ℕ) ≤ K)
    {A B : ℤ} (hA : 0 < A) (hB : 0 < B) (M N : ℕ) (t : ℝ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ S, (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
      ‖positiveTwistedRectangle q A B M N t‖) ≤
      (twistFactor t) ^ 2 * (divisorMaximum K : ℝ) *
        (2 * M * N * (1 + Real.log K) +
          4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2) := by
  let F := fun x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ => ‖positiveTwistedColumn x.1 A M t x.2‖
  let G := fun x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ => ‖positiveTwistedColumn x.1 B N t (↑x.2⁻¹ : ZMod (x.1 : ℕ))‖
  have hgain := zero_le_one.trans (twistFactor_ge_one t)
  have hlength (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ inverseIndices S) :
      F x ≤ twistFactor t * M ∧ G x ≤ twistFactor t * N := by
    constructor
    · exact (positive_column_length x.1 A M t x.2).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (twistFactor_ge_one t))
    · exact (positive_column_length x.1 B N t _).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (twistFactor_ge_one t))
  have hrep (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ inverseIndices S) :
      F x ≤ twistFactor t * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).1.natAbs : ℝ) ∧
      G x ≤ twistFactor t * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).2.natAbs : ℝ) := by
    have hq := hlo x.1 (mem_sigma.mp hx).1
    exact ⟨positive_column_signed hq hA M t x.2 hM, positive_column_signed hq hB N t x.2⁻¹ hN⟩
  have h := weighted_inverse_mean hK S hlo hhi F G hgain (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    (fun _ _ => ⟨norm_nonneg _, norm_nonneg _⟩) hlength hrep
  apply le_trans _ h
  unfold inverseIndices
  rw [sum_sigma]
  apply sum_le_sum
  intro q hq
  simp only [F, G, mul_assoc]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold positiveTwistedRectangle
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u hu
  simp only [norm_mul, F, G]
  exact le_rfl

end
end Erdos287.ClassicalDI.IntervalMean
