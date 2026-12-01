import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Line

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIFirstRKey (p : TypeIFirstPair) : ℕ × ℕ := (p.1.1, p.2.1)

theorem typeIFirstSubfibre_rimage_card_le (S : Finset TypeIFirstPair) (d : ℕ) (hd : 0 < d)
    (A : ℤ) (v : ℕ) (w : ℤ)
    (hS : ∀ p ∈ S, 0 < p.1.1 ∧ 0 < p.2.1) :
    ((typeIFirstSubfibre S d A (v, w)).image typeIFirstRKey).card ≤ v.divisors.card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    have hp' := mem_filter.mp hp
    have hv := congrArg Prod.fst hp'.2
    change d ^ 2 * p.1.1 * p.2.1 = v at hv
    have hpos := hS p hp'.1
    exact Nat.mem_divisors.mpr ⟨by rw [← hv]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
      by rw [← hv]; exact (Nat.mul_pos (Nat.mul_pos (pow_pos hd 2) hpos.1) hpos.2).ne'⟩
  · intro r hr s hs hfirst
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
    have hprod := congrArg Prod.fst ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    change d ^ 2 * p.1.1 * p.2.1 = d ^ 2 * q.1.1 * q.2.1 at hprod
    change p.1.1 = q.1.1 at hfirst
    change (p.1.1, p.2.1) = (q.1.1, q.2.1)
    apply Prod.ext
    · exact hfirst
    · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hd 2) (hS p (mem_filter.mp hp).1).1)
      simpa only [← hfirst] using hprod

theorem typeIFirstSubfibre_rslice_card_le
    (S : Finset TypeIFirstPair) (H : Finset ℕ) (L Y : ℕ) (hH : H ⊆ Ioc L (L + Y))
    (d : ℕ) (A : ℤ) (hA : A ≠ 0) (k : ℕ × ℤ) (r : ℕ × ℕ) (hr : 0 < r.1)
    (hS : ∀ p ∈ S, p.1.2 ∈ H ∧ p.2.2 ∈ H) :
    (((typeIFirstSubfibre S d A k).filter (fun p ↦ typeIFirstRKey p = r)).card : ℝ) ≤
      1 + (Y : ℝ) * r.1.gcd r.2 / r.1 := by
  classical
  let T := (typeIFirstSubfibre S d A k).filter (fun p ↦ typeIFirstRKey p = r)
  by_cases hT : T.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hT
    have hp₀' := mem_filter.mp hp₀
    have hp₀r := Prod.mk.inj hp₀'.2
    have hc : T.card ≤ (typeIFirstLineFibre H r.1 r.2
        ((p₀.1.2 : ℤ) * r.2 - (p₀.2.2 : ℤ) * r.1)).card := by
      apply card_le_card_of_injOn (fun p : TypeIFirstPair ↦ (p.1.2, p.2.2))
      · intro p hp
        have hp' := mem_filter.mp hp
        have hpr := Prod.mk.inj hp'.2
        have hh := hS p (mem_filter.mp hp'.1).1
        apply mem_filter.mpr ⟨mem_product.mpr hh, ?_⟩
        have he := congrArg Prod.snd ((mem_filter.mp hp'.1).2.trans
          (mem_filter.mp hp₀'.1).2.symm)
        change A * ((p.1.2 : ℤ) * p.2.1 - (p.2.2 : ℤ) * p.1.1) =
          A * ((p₀.1.2 : ℤ) * p₀.2.1 - (p₀.2.2 : ℤ) * p₀.1.1) at he
        simpa only [hpr.1, hpr.2, hp₀r.1, hp₀r.2] using mul_left_cancel₀ hA he
      · intro p hp q hq he
        have hpr := Prod.mk.inj (mem_filter.mp hp).2
        have hqr := Prod.mk.inj (mem_filter.mp hq).2
        exact Prod.ext (Prod.ext (hpr.1.trans hqr.1.symm) (Prod.mk.inj he).1)
          (Prod.ext (hpr.2.trans hqr.2.symm) (Prod.mk.inj he).2)
    have hcR : (T.card : ℝ) ≤ (typeIFirstLineFibre H r.1 r.2
        ((p₀.1.2 : ℤ) * r.2 - (p₀.2.2 : ℤ) * r.1)).card := by exact_mod_cast hc
    exact hcR.trans
      (typeIFirstLineFibre_card_le_real H L Y r.1 r.2 hH hr _)
  · have hz : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    change (T.card : ℝ) ≤ _
    rw [hz, card_empty, Nat.cast_zero]
    positivity

end

end Erdos287.PairPrimeMoment
