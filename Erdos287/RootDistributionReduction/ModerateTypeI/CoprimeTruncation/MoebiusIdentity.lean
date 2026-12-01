import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def commonMoebiusPrefix (K D r s : ℕ) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter (fun d ↦ d ≤ K),
    if d ∣ r ∧ d ∣ s then (ArithmeticFunction.moebius d : ℂ) else 0

theorem coprime_indicator_moebius_bounded (r s D : ℕ) (hr : 0 < r) (hs : 0 < s) (hprod : r * s ≤ D ^ 2) :
    (if r.Coprime s then (1 : ℂ) else 0) =
      ∑ d ∈ Icc 1 D, if d ∣ r ∧ d ∣ s then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  classical
  have hbound (d : ℕ) (hdr : d ∣ r) (hds : d ∣ s) : d ≤ D := by
    have hdd := Nat.mul_le_mul (Nat.le_of_dvd hr hdr) (Nat.le_of_dvd hs hds)
    nlinarith only [hprod, hdd]
  have he : r.divisors.filter (fun d ↦ d ∣ s) = (Icc 1 D).filter (fun d ↦ d ∣ r ∧ d ∣ s) := by
    ext d
    constructor
    · intro hd
      have hh := mem_filter.mp hd
      have hdr := Nat.dvd_of_mem_divisors hh.1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdr hr, hbound d hdr hh.2⟩, hdr, hh.2⟩
    · intro hd
      have hh := mem_filter.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hh.2.1, hr.ne'⟩, hh.2.2⟩
  have h := coprime_indicator_moebius hr.ne' s
  rw [← sum_filter, he, sum_filter] at h
  by_cases hc : r.Coprime s
  · simpa only [ite_eq_left hc.symm, ite_eq_left hc] using h
  · have hn : ¬s.Coprime r := fun hh ↦ hc hh.symm
    simpa only [ite_eq_right hn, ite_eq_right hc] using h

theorem commonMoebiusPrefix_error (r s K D : ℕ) (hr : 0 < r) (hs : 0 < s) (hprod : r * s ≤ D ^ 2) :
    (if r.Coprime s then (1 : ℂ) else 0) - commonMoebiusPrefix K D r s =
      ∑ d ∈ Ioc K D, if d ∣ r ∧ d ∣ s then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  classical
  have he : (Icc 1 D).filter (fun d ↦ ¬d ≤ K) = Ioc K D := by
    ext d
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  have hsum := sum_filter_add_sum_filter_not (Icc 1 D) (fun d ↦ d ≤ K)
    (fun d ↦ if d ∣ r ∧ d ∣ s then (ArithmeticFunction.moebius d : ℂ) else 0)
  rw [he] at hsum
  rw [coprime_indicator_moebius_bounded r s D hr hs hprod]
  unfold commonMoebiusPrefix
  rw [← hsum]
  ring

end

end Erdos287.PairPrimeMoment
