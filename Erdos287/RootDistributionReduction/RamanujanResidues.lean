import Erdos287.RootDistributionReduction.UnitFrequencyFibres
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem sum_unitIndicator_moebius (q : ℕ) [NeZero q] (z : ZMod q) :
    (if IsUnit z then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ z.val then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  classical
  have hg0 : q.gcd z.val ≠ 0 := (Nat.gcd_pos_of_pos_left z.val (NeZero.pos q)).ne'
  have hf : q.divisors.filter (fun d ↦ d ∣ z.val) = (q.gcd z.val).divisors := by
    ext d
    have hq0 := NeZero.ne q
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  have hs : (∑ d ∈ (q.gcd z.val).divisors, (ArithmeticFunction.moebius d : ℂ)) =
      if q.gcd z.val = 1 then 1 else 0 := by
    have hsZ : (∑ d ∈ (q.gcd z.val).divisors, ArithmeticFunction.moebius d) =
        if q.gcd z.val = 1 then 1 else 0 := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
    exact_mod_cast hsZ
  rw [← sum_filter, hf, hs]
  have hi : IsUnit z ↔ q.gcd z.val = 1 := by
    have hh := ZMod.isUnit_iff_coprime z.val q
    simp only [ZMod.natCast_zmod_val] at hh
    exact hh.trans Nat.coprime_comm
  simp only [hi]

theorem character_divisible_residues (q d : ℕ) [NeZero q] (hd : d ∣ q) [NeZero (q / d)] (h : ℤ) :
    (∑ z : ZMod q, if d ∣ z.val then ZMod.stdAddChar ((h : ZMod q) * z) else 0) =
      ∑ x : ZMod (q / d), ZMod.stdAddChar ((h : ZMod (q / d)) * x) := by
  classical
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd) hd0
  have hlt (x : ZMod (q / d)) : d * x.val < q := by
    calc
      _ < d * (q / d) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hd0
      _ = q := Nat.mul_div_cancel' hd
  have hval (x : ZMod (q / d)) : ((d * x.val : ℕ) : ZMod q).val = d * x.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt x)]
  rw [← sum_filter]
  symm
  apply sum_bij (fun (x : ZMod (q / d)) _ ↦ ((d * x.val : ℕ) : ZMod q))
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, by rw [hval]; exact Nat.dvd_mul_right _ _⟩
  · intro x hx y hy he
    apply ZMod.val_injective (q / d)
    exact Nat.mul_left_cancel hd0 (by simpa only [hval] using congrArg ZMod.val he)
  · intro z hz
    have hdz := (mem_filter.mp hz).2
    have hdivlt : z.val / d < q / d := by
      apply (Nat.div_lt_iff_lt_mul hd0).mpr
      rw [Nat.div_mul_cancel hd]
      exact ZMod.val_lt z
    refine ⟨(z.val / d : ZMod (q / d)), mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdivlt, Nat.mul_div_cancel' hdz,
      ZMod.natCast_zmod_val]
  · intro x hx
    have hh := stdAddChar_reduction (q / d) q (Nat.div_dvd_of_dvd hd) h
      (x.val : ZMod q)
    rw [Nat.div_div_self hd (NeZero.ne q)] at hh
    simp only [map_natCast, ZMod.natCast_zmod_val] at hh
    rw [hh]
    congr 1
    simp only [Nat.cast_mul]
    ring

end

end Erdos287.PairPrimeMoment
