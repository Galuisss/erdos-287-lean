import Erdos287.RoughFactors.Intervals

/-! The coprime-filter form used by the actual convolution boxes. -/

namespace Erdos287.RoughMoebius

lemma isRough_iff_base_coprime (w : ℝ) (d n : ℕ) (hn : n ≠ 0) :
    isRough w d n ↔ isRough w 1 n ∧ n.Coprime d := by
  constructor
  · intro h
    refine ⟨fun p hp => ⟨(h p hp).1, (Nat.prime_of_mem_primeFactors hp).not_dvd_one⟩, ?_⟩
    apply Nat.coprime_of_dvd'
    intro p hp hpn hpd
    exact ((h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)).2 hpd).elim
  · rintro ⟨h, hc⟩ p hp
    refine ⟨(h p hp).1, fun hpd => ?_⟩
    have hu : IsUnit p := Nat.coprime_iff_isRelPrime.mp hc (Nat.dvd_of_mem_primeFactors hp) hpd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (isUnit_iff_dvd_one.mp hu)

end Erdos287.RoughMoebius

namespace Erdos287.RoughFactors

open Finset

theorem rough_factor_interval_coprime_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (kind : Kind) {T w : ℝ} {d L U : ℕ}
    (hT : Real.exp 2000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hLU : L ≤ U) (hTL : T ≤ (L : ℝ)) (hUT : (U : ℝ) ≤ 2 * T)
    (hw : Real.exp 2 ≤ w) (hd : 1 ≤ d) :
    ‖∑ n ∈ Icc L U, (if n.Coprime d then
      (if RoughMoebius.isRough w 1 n then factor kind n else 0) else 0) * χ (n : ZMod q)‖ ≤
      10 * (1 + Real.log (2 * T)) * envelope T w d := by
  classical
  have h := rough_factor_interval_bound χ hχ kind hT hq hLU hTL hUT hw hd
  rw [sum_filter] at h
  convert h using 1
  apply congrArg norm
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by
    have ht0 := (Real.exp_pos 2000000).trans_le hT
    have hnL : (L : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hnr : (0 : ℝ) < n := ht0.trans_le (hTL.trans hnL)
    exact_mod_cast hnr.ne'
  by_cases hr : RoughMoebius.isRough w 1 n <;> by_cases hc : n.Coprime d <;>
    simp [RoughMoebius.isRough_iff_base_coprime w d n hn0, hr, hc]

end Erdos287.RoughFactors
