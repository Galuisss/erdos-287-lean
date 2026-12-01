import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.Fixed

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIISharedZeroLine_dvd (H : Finset ℕ) (n n' : ℕ) (hn : 0 < n)
    (p : ℕ × ℕ) (hp : p ∈ typeIFirstLineFibre H n n' 0) :
    n / n.gcd n' ∣ p.1 := by
  letI : NeZero n := ⟨hn.ne'⟩
  have he := congrArg (fun z : ℤ => (z : ZMod n)) (mem_filter.mp hp).2
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, sub_zero, Int.cast_zero] at he
  have hm : p.1 * n' ≡ 0 * n' [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_zero, zero_mul] using he
  exact Nat.modEq_zero_iff_dvd.mp (hm.cancel_right_div_gcd hn)

theorem typeIISharedZeroLine_card (H : Finset ℕ) (Y n n' : ℕ)
    (hH : H ⊆ Icc 1 Y) (hn : 0 < n) :
    (typeIFirstLineFibre H n n' 0).card ≤ Y / (n / n.gcd n') := by
  have hg := Nat.gcd_pos_of_pos_left n' hn
  have hs : 0 < n / n.gcd n' := Nat.div_pos (Nat.gcd_le_left n' hn) hg
  have hc : (Icc 1 (Y / (n / n.gcd n'))).card = Y / (n / n.gcd n') := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hc]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 / (n / n.gcd n'))
    (t := Icc 1 (Y / (n / n.gcd n')))
  · intro p hp
    have hi := mem_Icc.mp (hH (mem_product.mp (mem_filter.mp hp).1).1)
    have hd := typeIISharedZeroLine_dvd H n n' hn p hp
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi.1 hd) hs,
      Nat.div_le_div_right hi.2⟩
  · intro p hp q hq he
    change p.1 / (n / n.gcd n') = q.1 / (n / n.gcd n') at he
    have hpdiv := Nat.div_mul_cancel (typeIISharedZeroLine_dvd H n n' hn p hp)
    have hqdiv := Nat.div_mul_cancel (typeIISharedZeroLine_dvd H n n' hn q hq)
    have hfirst : p.1 = q.1 := by rw [← hpdiv, he, hqdiv]
    apply Prod.ext hfirst
    have hdet := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have hz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    apply Int.natCast_inj.mp
    apply mul_right_cancel₀ hz
    rw [hfirst] at hdet
    linarith only [hdet]

theorem typeIISharedZeroLine_card_real (H : Finset ℕ) (Y n n' : ℕ)
    (hH : H ⊆ Icc 1 Y) (hn : 0 < n) :
    ((typeIFirstLineFibre H n n' 0).card : ℝ) ≤ (Y : ℝ) * n.gcd n' / n := by
  have hg := Nat.gcd_pos_of_pos_left n' hn
  have hs : 0 < n / n.gcd n' := Nat.div_pos (Nat.gcd_le_left n' hn) hg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hgR : (0 : ℝ) < n.gcd n' := by exact_mod_cast hg
  have hsR : (0 : ℝ) < ((n / n.gcd n' : ℕ) : ℝ) := by exact_mod_cast hs
  have he : ((n / n.gcd n' : ℕ) : ℝ) * n.gcd n' = n := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left n n')
  calc
    _ ≤ ((Y / (n / n.gcd n') : ℕ) : ℝ) := by
      exact_mod_cast typeIISharedZeroLine_card H Y n n' hH hn
    _ ≤ (Y : ℝ) / ((n / n.gcd n' : ℕ) : ℝ) := Nat.cast_div_le
    _ = _ := by field_simp; nlinarith only [he]

def typeIISharedZeroCount (N H : Finset ℕ) : ℕ :=
  ∑ p ∈ N ×ˢ N, (typeIFirstLineFibre H p.1 p.2 0).card

theorem typeIISharedZeroCount_bound (N H : Finset ℕ) (V Y : ℕ)
    (hV : 0 < V) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (D : ℝ) (hD : 0 ≤ D) (hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D) :
    (typeIISharedZeroCount N H : ℝ) ≤ 2 * D * V * Y := by
  calc
    _ = ∑ p ∈ N ×ˢ N, ((typeIFirstLineFibre H p.1 p.2 0).card : ℝ) := by
      simp only [typeIISharedZeroCount, Nat.cast_sum]
    _ ≤ ∑ p ∈ N ×ˢ N, (Y : ℝ) * p.1.gcd p.2 / p.1 := by
      apply sum_le_sum
      intro p hp
      have hn := (mem_product.mp hp).1
      exact typeIISharedZeroLine_card_real H Y p.1 p.2 hH
        (hV.trans_le (mem_Ico.mp (hN hn)).1)
    _ = (Y : ℝ) * ∑ n ∈ N, ∑ n' ∈ N, (n.gcd n' : ℝ) / n := by
      simp only [mul_div_assoc, ← mul_sum, sum_product]
    _ ≤ (Y : ℝ) * (2 * D * V) := mul_le_mul_of_nonneg_left
      (typeIFirst_Ico_gcd_sum_le N V hV hN D hD hdiv) (by positivity)
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
