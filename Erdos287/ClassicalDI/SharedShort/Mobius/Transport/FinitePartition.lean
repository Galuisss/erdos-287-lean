import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.BoxData
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.NaturalRows
import Erdos287.ClassicalDI.GammaCount.Finite

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform

/-- Two finite fibre partitions, retaining the original summands. -/
theorem finite_box_partition {ι κ μ E : Type*} [DecidableEq ι] [DecidableEq κ]
    [DecidableEq μ] [AddCommMonoid E] (Ps : Finset ι) (Ms : Finset μ) (Ts : Finset κ)
    (cp : ι → ℕ) (ct : κ → ℕ) (F : ι → μ → κ → E) :
    (∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, F p m t) =
      ∑ c ∈ Ps.image cp, ∑ j ∈ Ts.image ct,
        ∑ p ∈ Ps.filter (fun p => cp p = c), ∑ m ∈ Ms,
          ∑ t ∈ Ts.filter (fun t => ct t = j), F p m t := by
  calc
    _ = ∑ c ∈ Ps.image cp, ∑ p ∈ Ps.filter (fun p => cp p = c),
        ∑ m ∈ Ms, ∑ t ∈ Ts, F p m t :=
      (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem cp hp) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro c hc
      calc
        _ = ∑ p ∈ Ps.filter (fun p => cp p = c), ∑ m ∈ Ms,
            ∑ j ∈ Ts.image ct, ∑ t ∈ Ts.filter (fun t => ct t = j), F p m t := by
          apply sum_congr rfl
          intro p hp
          apply sum_congr rfl
          intro m hm
          exact (sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem ct ht) _).symm
        _ = _ := by
          simp_rw [sum_comm (s := Ms) (t := Ts.image ct)]
          rw [sum_comm]

/-- Dyadic period cells have the same original scalar C and ratio at most two. -/
theorem dyadic_period_window {ι : Type*} (Ps : Finset ι) (C : ι → ℕ) (c : ℕ)
    (hC : ∀ p ∈ Ps, 0 < C p) :
    ∀ p ∈ Ps.filter (fun p => Nat.log 2 (C p) = c),
      (2 : ℝ) ^ c ≤ C p ∧ (C p : ℝ) ≤ 2 * (2 : ℝ) ^ c := by
  intro p hp
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  have hb := (Nat.log_eq_iff (Or.inr ⟨by norm_num, (hC p hp).ne'⟩)).mp he
  constructor
  · exact_mod_cast hb.1
  · have hh : (C p : ℝ) < (2 : ℝ) ^ (c + 1) := by exact_mod_cast hb.2
    rw [pow_succ] at hh
    linarith

/-- Dyadic t cells are genuine positive native row annuli. -/
theorem dyadic_t_window (Ts : Finset ℕ+) (j : ℕ) :
    ∀ t : ℕ+, t ∈ Ts.filter (fun t : ℕ+ => Nat.log 2 (t : ℕ) = j) →
      (2 : ℝ) ^ j ≤ |(t : ℝ)| ∧ |(t : ℝ)| ≤ 2 * (2 : ℝ) ^ j := by
  intro t ht
  have hb := (Nat.log_eq_iff (Or.inr ⟨by norm_num, t.pos.ne'⟩)).mp (mem_filter.mp ht).2
  have htR : 0 ≤ (t : ℝ) := by positivity
  rw [abs_of_nonneg htR]
  constructor
  · exact_mod_cast hb.1
  · have hh : (t : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hb.2
    rw [pow_succ] at hh
    linarith

/-- Exact finite completion from natural rows to the positive native row interface. -/
theorem positive_row_sum {E : Type*} [AddCommMonoid E]
    (Ms Ts : Finset ℕ) (hMs : ∀ m ∈ Ms, 0 < m) (hTs : ∀ t ∈ Ts, 0 < t)
    (F : ℕ → ℕ → E) :
    (∑ m ∈ Ms, ∑ t ∈ Ts, F m t) =
      ∑ m ∈ (Ms.subtype (0 < ·) : Finset ℕ+),
        ∑ t ∈ (Ts.subtype (0 < ·) : Finset ℕ+), F m t := by
  symm
  calc
    _ = ∑ m ∈ Ms, ∑ t ∈ (Ts.subtype (0 < ·) : Finset ℕ+), F m t :=
      sum_subtype_of_mem _ hMs
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      exact sum_subtype_of_mem _ hTs

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
