import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Native

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIFirstLineFibre (H : Finset ℕ) (r₁ r₂ : ℕ) (t : ℤ) : Finset (ℕ × ℕ) :=
  (H ×ˢ H).filter (fun h ↦ (h.1 : ℤ) * r₂ - (h.2 : ℤ) * r₁ = t)

theorem typeIFirstLineFibre_modEq (H : Finset ℕ) (r₁ r₂ : ℕ) (hr₁ : 0 < r₁)
    (t : ℤ) (p q : ℕ × ℕ) (hp : p ∈ typeIFirstLineFibre H r₁ r₂ t)
    (hq : q ∈ typeIFirstLineFibre H r₁ r₂ t) :
    p.1 ≡ q.1 [MOD r₁ / r₁.gcd r₂] := by
  letI : NeZero r₁ := ⟨hr₁.ne'⟩
  have hdet := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  have hh := congrArg (fun z : ℤ ↦ (z : ZMod r₁)) hdet
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    sub_zero] at hh
  have hmod : p.1 * r₂ ≡ q.1 * r₂ [MOD r₁] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul] using hh
  exact hmod.cancel_right_div_gcd hr₁

/-- Integer points on the actual determinant line, retaining the gcd spacing. -/
theorem typeIFirstLineFibre_card_le (H : Finset ℕ) (L Y r₁ r₂ : ℕ)
    (hH : H ⊆ Ioc L (L + Y)) (hr₁ : 0 < r₁) (t : ℤ) :
    (typeIFirstLineFibre H r₁ r₂ t).card ≤ Y / (r₁ / r₁.gcd r₂) + 1 := by
  classical
  rw [← card_range (Y / (r₁ / r₁.gcd r₂) + 1)]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ (p.1 - L) / (r₁ / r₁.gcd r₂))
    (t := range (Y / (r₁ / r₁.gcd r₂) + 1))
  · intro p hp
    have hi := mem_Ioc.mp (hH (mem_product.mp (mem_filter.mp hp).1).1)
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p.1 - L ≤ Y))
  · intro p hp q hq he
    have hip := mem_Ioc.mp (hH (mem_product.mp (mem_filter.mp hp).1).1)
    have hiq := mem_Ioc.mp (hH (mem_product.mp (mem_filter.mp hq).1).1)
    have hmod := (typeIFirstLineFibre_modEq H r₁ r₂ hr₁ t p q hp hq).sub_right hip.1.le hiq.1.le
    have hpn := Nat.mod_add_div (p.1 - L) (r₁ / r₁.gcd r₂)
    have hqn := Nat.mod_add_div (q.1 - L) (r₁ / r₁.gcd r₂)
    change (p.1 - L) / (r₁ / r₁.gcd r₂) = (q.1 - L) / (r₁ / r₁.gcd r₂) at he
    rw [he, hmod] at hpn
    have hfirst : p.1 = q.1 := by omega
    apply Prod.ext hfirst
    have hdet := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have hz : (r₁ : ℤ) ≠ 0 := by exact_mod_cast hr₁.ne'
    apply Int.natCast_inj.mp
    apply mul_right_cancel₀ hz
    rw [hfirst] at hdet
    linarith only [hdet]

theorem typeIFirstLineFibre_card_le_real (H : Finset ℕ) (L Y r₁ r₂ : ℕ)
    (hH : H ⊆ Ioc L (L + Y)) (hr₁ : 0 < r₁) (t : ℤ) :
    ((typeIFirstLineFibre H r₁ r₂ t).card : ℝ) ≤
      1 + (Y : ℝ) * r₁.gcd r₂ / r₁ := by
  have hg := Nat.gcd_pos_of_pos_left r₂ hr₁
  have hstep : 0 < r₁ / r₁.gcd r₂ :=
    Nat.div_pos (Nat.gcd_le_left r₂ hr₁) hg
  have hrR : (0 : ℝ) < r₁ := by exact_mod_cast hr₁
  have hgR : (0 : ℝ) < r₁.gcd r₂ := by exact_mod_cast hg
  have hsR : (0 : ℝ) < (r₁ / r₁.gcd r₂ : ℕ) := by exact_mod_cast hstep
  have hmul : ((r₁ / r₁.gcd r₂ : ℕ) : ℝ) * r₁.gcd r₂ = r₁ := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left r₁ r₂)
  calc
    _ ≤ ((Y / (r₁ / r₁.gcd r₂) : ℕ) : ℝ) + 1 := by
      exact_mod_cast typeIFirstLineFibre_card_le H L Y r₁ r₂ hH hr₁ t
    _ ≤ (Y : ℝ) / ((r₁ / r₁.gcd r₂ : ℕ) : ℝ) + 1 :=
      add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl
    _ = _ := by field_simp; nlinarith only [hmul]

end

end Erdos287.PairPrimeMoment
