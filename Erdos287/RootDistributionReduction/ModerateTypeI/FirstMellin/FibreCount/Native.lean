import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.WFColumn
import Erdos287.ProgressionDivisors.Counting

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

abbrev TypeIFirstPair := (ℕ × ℕ) × (ℕ × ℕ)

def typeIFirstNativeKey (d : ℕ) (A : ℤ) (p : TypeIFirstPair) : ℕ × ℤ :=
  (typeIFirstNativeModulus d p, typeIFirstNativeFrequency A p)

/-- An actual finite subfamily can retain every arithmetic coprimality restriction. -/
def typeIFirstSubfibre (S : Finset TypeIFirstPair) (d : ℕ) (A : ℤ) (k : ℕ × ℤ) :
    Finset TypeIFirstPair := S.filter (fun p ↦ typeIFirstNativeKey d A p = k)

def typeIFirstFibreEnergy (S : Finset TypeIFirstPair) (d : ℕ) (A : ℤ) : ℕ :=
  ∑ k ∈ S.image (typeIFirstNativeKey d A), (typeIFirstSubfibre S d A k).card ^ 2

theorem typeIFirstSubfibre_native (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (a b : ZMod F) (d : ℕ) (A : ℤ) (v : ℕ) (w : ℤ) :
    typeIFirstSubfibre (typeIFirstRowCarrier R H F a b ×ˢ
      typeIFirstRowCarrier R H F a b) d A (v, w) =
      typeIFirstNativeFibre R H F a b d A v w := by
  ext p
  simp [typeIFirstSubfibre, typeIFirstNativeKey, typeIFirstNativeFibre]

theorem typeIFirstFibreEnergy_reindex (S : Finset TypeIFirstPair) (d : ℕ) (A : ℤ) :
    typeIFirstFibreEnergy S d A =
      ∑ p ∈ S, (typeIFirstSubfibre S d A (typeIFirstNativeKey d A p)).card := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := typeIFirstNativeKey d A)
    (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩)
    (fun p ↦ (typeIFirstSubfibre S d A (typeIFirstNativeKey d A p)).card)]
  unfold typeIFirstFibreEnergy
  apply sum_congr rfl
  intro k hk
  change (typeIFirstSubfibre S d A k).card ^ 2 = _
  calc
    _ = ∑ _p ∈ typeIFirstSubfibre S d A k, (typeIFirstSubfibre S d A k).card := by simp [pow_two]
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]

theorem typeIFirstFibreEnergy_le (S : Finset TypeIFirstPair) (d : ℕ) (A : ℤ)
    (B : TypeIFirstPair → ℕ)
    (hB : ∀ p ∈ S, (typeIFirstSubfibre S d A (typeIFirstNativeKey d A p)).card ≤ B p) :
    typeIFirstFibreEnergy S d A ≤ ∑ p ∈ S, B p := by
  rw [typeIFirstFibreEnergy_reindex]
  exact sum_le_sum hB

theorem typeIFirstNativeKey_eq_iff (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0)
    (p q : TypeIFirstPair) :
    typeIFirstNativeKey d A p = typeIFirstNativeKey d A q ↔
      p.1.1 * p.2.1 = q.1.1 * q.2.1 ∧
        (p.1.2 : ℤ) * p.2.1 - (p.2.2 : ℤ) * p.1.1 =
          (q.1.2 : ℤ) * q.2.1 - (q.2.2 : ℤ) * q.1.1 := by
  simp only [typeIFirstNativeKey, Prod.mk.injEq, typeIFirstNativeModulus,
    typeIFirstNativeFrequency]
  constructor
  · rintro ⟨hv, hw⟩
    constructor
    · apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
      simpa only [mul_assoc] using hv
    · exact mul_left_cancel₀ hA hw
  · rintro ⟨hv, hw⟩
    exact ⟨by simpa only [mul_assoc] using congrArg (fun n ↦ d ^ 2 * n) hv,
      congrArg (fun n ↦ A * n) hw⟩

/-- In a same-frequency pair, a nonzero determinant fixes the common frequency. -/
theorem typeIFirstPair_eq_of_same_r_equal_h (d : ℕ) (hd : 0 < d) (A : ℤ)
    (p q : TypeIFirstPair) (hp : p.1.2 = p.2.2) (hq : q.1.2 = q.2.2)
    (hr : 0 < p.1.1) (hrq : p.1.1 = q.1.1)
    (hk : typeIFirstNativeKey d A p = typeIFirstNativeKey d A q)
    (hw : typeIFirstNativeFrequency A p ≠ 0) : p = q := by
  have hA : A ≠ 0 := by
    intro h
    exact hw (by simp [typeIFirstNativeFrequency, h])
  obtain ⟨hv, hdet⟩ := (typeIFirstNativeKey_eq_iff d hd A hA p q).mp hk
  have hr₂ : p.2.1 = q.2.1 := by
    rw [← hrq] at hv
    exact Nat.eq_of_mul_eq_mul_left hr hv
  have hfactor : A * ((p.2.1 : ℤ) - p.1.1) ≠ 0 := by
    intro h
    apply hw
    calc
      typeIFirstNativeFrequency A p =
          (A * ((p.2.1 : ℤ) - p.1.1)) * p.1.2 := by
        simp only [typeIFirstNativeFrequency, ← hp]
        ring
      _ = 0 := by rw [h, zero_mul]
  have hh : p.1.2 = q.1.2 := by
    apply Int.natCast_inj.mp
    apply mul_left_cancel₀ hfactor
    have hfreq := congrArg Prod.snd hk
    change typeIFirstNativeFrequency A p = typeIFirstNativeFrequency A q at hfreq
    simp only [typeIFirstNativeFrequency, ← hp, ← hq, ← hrq, ← hr₂] at hfreq
    nlinarith only [hfreq]
  exact Prod.ext (Prod.ext hrq hh) (Prod.ext hr₂ (hp.symm.trans (hh.trans hq)))

/-- The small-frequency branch has at most one point per divisor of the product. -/
theorem typeIFirstSubfibre_card_le_divisors_of_equal_h
    (S : Finset TypeIFirstPair) (d : ℕ) (hd : 0 < d) (A : ℤ) (v : ℕ) (w : ℤ)
    (hw : w ≠ 0) (hS : ∀ p ∈ S, 0 < p.1.1 ∧ 0 < p.2.1 ∧ p.1.2 = p.2.2) :
    (typeIFirstSubfibre S d A (v, w)).card ≤ v.divisors.card := by
  classical
  apply card_le_card_of_injOn (fun p : TypeIFirstPair ↦ p.1.1)
  · intro p hp
    have hmem := mem_filter.mp hp
    have hv := congrArg Prod.fst hmem.2
    change d ^ 2 * p.1.1 * p.2.1 = v at hv
    have hpS := hS p hmem.1
    exact Nat.mem_divisors.mpr ⟨by rw [← hv]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
      by rw [← hv]; exact (Nat.mul_pos (Nat.mul_pos (pow_pos hd 2) hpS.1) hpS.2.1).ne'⟩
  · intro p hp q hq he
    have hp' := mem_filter.mp hp
    have hq' := mem_filter.mp hq
    have hpS := hS p hp'.1
    have hqS := hS q hq'.1
    apply typeIFirstPair_eq_of_same_r_equal_h d hd A p q hpS.2.2 hqS.2.2 hpS.1 he
      (hp'.2.trans hq'.2.symm)
    have hh := congrArg Prod.snd hp'.2
    change typeIFirstNativeFrequency A p = w at hh
    exact hh.symm ▸ hw

end

end Erdos287.PairPrimeMoment
