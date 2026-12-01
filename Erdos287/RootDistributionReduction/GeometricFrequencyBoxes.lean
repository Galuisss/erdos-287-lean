import Erdos287.RootDistributionReduction.PoissonBlockMellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set

def geometricFrequencyBoxIndex (h b : ℤ) (L : ℕ) : ℕ × ℕ × ℕ :=
  (Nat.log 2 h.natAbs, Nat.log 2 b.toNat, Nat.log 2 L)

/-- Exact disjoint regrouping; all original CRT and Fourier-frequency
predicates stay inside the actual finite carrier. -/
theorem sum_geometricFrequencyBoxes {ι : Type*} (Q : Finset ι)
    (h b : ι → ℤ) (L : ι → ℕ) (F : ι → ℂ) :
    ∑ t ∈ Q, F t =
      ∑ ν ∈ Q.image (fun t ↦ geometricFrequencyBoxIndex (h t) (b t) (L t)),
        ∑ t ∈ Q.filter (fun t ↦ geometricFrequencyBoxIndex (h t) (b t) (L t) = ν), F t := by
  classical
  exact (sum_fiberwise_of_maps_to (fun t ht ↦ mem_image_of_mem _ ht) F).symm

theorem geometricFrequencyBox_rectangular {h b : ℤ} {L : ℕ} {ν : ℕ × ℕ × ℕ}
    (hh : h ≠ 0) (hb : 0 < b) (hL : L ≠ 0)
    (hν : geometricFrequencyBoxIndex h b L = ν) :
    |(h : ℝ)| ∈ Icc ((2 : ℝ) ^ ν.1) (2 * (2 : ℝ) ^ ν.1) ∧
      (b : ℝ) ∈ Icc ((2 : ℝ) ^ ν.2.1) (2 * (2 : ℝ) ^ ν.2.1) ∧
      (L : ℝ) ∈ Icc ((2 : ℝ) ^ ν.2.2) (2 * (2 : ℝ) ^ ν.2.2) := by
  subst ν
  have hhc := dyadic_positive_bounds (Int.natAbs_ne_zero.mpr hh)
  have hbc := dyadic_positive_bounds (Nat.ne_zero_of_lt (Int.pos_iff_toNat_pos.mp hb))
  have hLc := dyadic_positive_bounds hL
  have hbcast : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb.le
  have hhcast : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by simp
  simp only [geometricFrequencyBoxIndex]
  constructor
  · simpa only [Set.mem_Icc, hhcast] using hhc
  · constructor
    · simpa only [Set.mem_Icc, hbcast] using hbc
    · exact hLc

theorem poissonDyadicY_fixed_on_box {h b : ℤ} {L : ℕ} {ν : ℕ × ℕ × ℕ}
    (hν : geometricFrequencyBoxIndex h b L = ν) :
    poissonDyadicY h.natAbs b.toNat L = poissonBlockY ((2 : ℝ) ^ ν.1)
      ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2) := by
  subst ν
  rfl

end

end Erdos287.PairPrimeMoment
