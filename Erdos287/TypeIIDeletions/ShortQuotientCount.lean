import Erdos287.TypeIIDeletions.CrossQuotientArithmetic
import Erdos287.TypeIIDeletions.CommonPrime

namespace Erdos287.TypeIIDeletions

open scoped Classical
open Erdos287.AffineDivisorMean

noncomputable def Region.shortQuotient {ι : Type*} (R : Region ι) (p : ℕ) : Finset Index :=
  R.domain.filter fun z => p ∣ z.2.1 ∧ p ∣ R.labelValue z (false, true)

theorem unit_intCast_mul_of_dvd (a : ℤ) (s p : ℕ) (hp : p.Prime)
    (hs : IsUnit (a : ZMod s)) (hps : p ∣ s) : IsUnit (a : ZMod (s * p)) := by
  have hc := hs
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime,
    Int.natAbs_natCast] at hc
  have hpa : ¬p ∣ a.natAbs := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hps)
  exact unit_intCast_mul_modulus a s p hp hs (by simpa only [← Int.natCast_dvd] using hpa)

theorem Region.moduli_multiples_card {ι : Type*} (R : Region ι) (p : ℕ) :
    (((R.moduli.filter fun s => p ∣ s)).card : ℝ) ≤ 8 * R.S / p := by
  have hsub : R.moduli.filter (fun s => p ∣ s) ⊆
      (Finset.Ioc 0 R.sMax).filter (fun s => p ∣ s) := by
    intro s hs
    obtain ⟨hs, hps⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨R.moduli_pos hs, (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2⟩, hps⟩
  calc
    _ ≤ (((Finset.Ioc 0 R.sMax).filter (fun s => p ∣ s)).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ = ((R.sMax / p : ℕ) : ℝ) := by rw [Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ (R.sMax : ℝ) / p := Nat.cast_div_le
    _ ≤ _ := div_le_div_of_nonneg_right R.s_upper (Nat.cast_nonneg _)

theorem Region.shortQuotient_card {ι : Type*} (R : Region ι) (p : ℕ) (hp : p.Prime) :
    ((R.shortQuotient p).card : ℝ) ≤
      100000 * (R.volume / (p : ℝ) ^ 2 + R.M * R.V / p) := by
  have hM := R.M_nonneg
  have hV := R.V_nonneg
  have hS := R.S_pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  let SP := R.moduli.filter fun s => p ∣ s
  let first := fun u s => (R.nBox false).filter fun n : ℕ =>
    ((u * n : ℕ) : ZMod (s * p)) = (R.root : ZMod (s * p))
  let B : Finset Index := (Finset.Icc 1 R.uMax).sigma fun u => SP.sigma fun s =>
    (first u s).sigma fun _ => R.progression true u s
  have hsub : R.shortQuotient p ⊆ B := by
    intro z hz
    obtain ⟨hz, hps, hpq⟩ := Finset.mem_filter.mp hz
    have hu := Finset.mem_sigma.mp hz
    have hs := Finset.mem_sigma.mp hu.2
    have hn := Finset.mem_sigma.mp hs.2
    have hn₁ := Finset.mem_filter.mp hn.1
    have hq : p ∣ (((z.1 : ℤ) * z.2.2.1 - R.root) / z.2.1).natAbs := by
      simpa [Region.labelValue, Region.factorValue, Index.column, dispersionValue] using hpq
    exact Finset.mem_sigma.mpr ⟨hu.1, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨hs.1, hps⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨hn₁.1,
          quotient_divisor_congruence _ _ _ _ _ hn₁.2 hq⟩, hn.2⟩⟩⟩
  have hlen (b : Bool) : (R.lengthN b : ℝ) ≤ 8 * R.V :=
    (by exact_mod_cast Nat.le_add_left (R.lengthN b) (R.lowerN b) :
      (R.lengthN b : ℝ) ≤ (R.lowerN b + R.lengthN b : ℕ)).trans (R.n_end_upper b)
  have hinv (s : ℕ) (hs : s ∈ SP) : (1 : ℝ) / s ≤ 4 / R.S := by
    have hs₁ := (Finset.mem_filter.mp hs).1
    have hs0 : (0 : ℝ) < s := by exact_mod_cast R.moduli_pos hs₁
    apply (div_le_div_iff₀ hs0 hS).mpr
    have hlow : (R.sMin : ℝ) ≤ s := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₁).1).1
    linarith only [hlow, R.s_lower]
  have hfirst (u s : ℕ) (hs : s ∈ SP) :
      ((first u s).card : ℝ) ≤ 32 * R.V / (R.S * p) + 1 := by
    obtain ⟨hs₁, hps⟩ := Finset.mem_filter.mp hs
    have : NeZero (s * p) := ⟨(Nat.mul_pos (R.moduli_pos hs₁) hp.pos).ne'⟩
    have hu := unit_intCast_mul_of_dvd R.root s p hp (Finset.mem_filter.mp hs₁).2 hps
    have hc := product_congruence_card (R.lowerN false) (R.lengthN false) (s * p) u R.root hu
    change ((first u s).card : ℝ) ≤ _ at hc ⊢
    have hh : (R.lengthN false : ℝ) / ((s : ℝ) * p) ≤
        32 * R.V / (R.S * p) := by
      calc
        _ ≤ 8 * R.V / ((s : ℝ) * p) := div_le_div_of_nonneg_right (hlen false) (by positivity)
        _ = (8 * R.V / p) * ((1 : ℝ) / s) := by ring
        _ ≤ (8 * R.V / p) * (4 / R.S) :=
          mul_le_mul_of_nonneg_left (hinv s (Finset.mem_filter.mpr ⟨hs₁, hps⟩)) (by positivity)
        _ = _ := by ring
    have hc' : ((first u s).card : ℝ) ≤ (R.lengthN false : ℝ) / ((s : ℝ) * p) + 1 := by
      simpa only [first, Region.nBox, Nat.cast_mul] using hc
    exact hc'.trans (add_le_add hh le_rfl)
  have hsecond (u s : ℕ) (hs : s ∈ SP) :
      ((R.progression true u s).card : ℝ) ≤ 32 * R.V / R.S + 1 := by
    have hs₁ := (Finset.mem_filter.mp hs).1
    have : NeZero s := ⟨(R.moduli_pos hs₁).ne'⟩
    have hc := product_congruence_card (R.lowerN true) (R.lengthN true) s u R.root
      (Finset.mem_filter.mp hs₁).2
    have hh : (R.lengthN true : ℝ) / s ≤ 32 * R.V / R.S := by
      calc
        _ ≤ 8 * R.V / s := div_le_div_of_nonneg_right (hlen true) (Nat.cast_nonneg _)
        _ = (8 * R.V) * ((1 : ℝ) / s) := by ring
        _ ≤ (8 * R.V) * (4 / R.S) :=
          mul_le_mul_of_nonneg_left (hinv s hs) (by positivity)
        _ = _ := by ring
    exact hc.trans (add_le_add hh le_rfl)
  have hcount : ((R.shortQuotient p).card : ℝ) ≤
      (8 * R.M) * (8 * R.S / p) *
        (32 * R.V / (R.S * p) + 1) * (32 * R.V / R.S + 1) := by
    calc
      _ ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = ∑ u ∈ Finset.Icc 1 R.uMax, ∑ s ∈ SP, ∑ _n ∈ first u s,
          ((R.progression true u s).card : ℝ) := by
        simp only [B, Finset.card_sigma, Nat.cast_sum]
      _ ≤ ∑ _u ∈ Finset.Icc 1 R.uMax, ∑ _s ∈ SP,
          (32 * R.V / (R.S * p) + 1) * (32 * R.V / R.S + 1) := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro s hs
        calc
          _ ≤ ∑ _n ∈ first u s, (32 * R.V / R.S + 1) :=
            Finset.sum_le_sum (fun _ _ => hsecond u s hs)
          _ = ((first u s).card : ℝ) * (32 * R.V / R.S + 1) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hfirst u s hs) (by positivity)
      _ = (R.uMax : ℝ) * (SP.card : ℝ) *
          (32 * R.V / (R.S * p) + 1) * (32 * R.V / R.S + 1) := by simp; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul R.u_range (R.moduli_multiples_card p)
          (Nat.cast_nonneg _) (by positivity)
  have hMV : R.M * R.V ≤ R.volume := by
    unfold Region.volume
    apply (le_div_iff₀ hS).mpr
    have ht := mul_le_mul_of_nonneg_left R.S_le_V (mul_nonneg hM hV)
    nlinarith only [ht]
  have hsmall : R.M * R.S / p ≤ R.M * R.V / p :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left R.S_le_V hM) hpR.le
  have hmain : R.M * R.V / (p : ℝ) ^ 2 ≤ R.volume / (p : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hMV (sq_nonneg _)
  have he : (8 * R.M) * (8 * R.S / p) *
      (32 * R.V / (R.S * p) + 1) * (32 * R.V / R.S + 1) =
      65536 * (R.volume / (p : ℝ) ^ 2) + 2048 * (R.M * R.V / (p : ℝ) ^ 2) +
        2048 * (R.M * R.V / p) + 64 * (R.M * R.S / p) := by
    unfold Region.volume
    field_simp [hS.ne', hpR.ne']
    <;> ring
  apply hcount.trans
  rw [he]
  have hm0 := div_nonneg R.volume_nonneg (sq_nonneg (p : ℝ))
  have ht0 : 0 ≤ R.M * R.V / p := by positivity
  linarith only [hmain, hsmall, hm0, ht0]

end Erdos287.TypeIIDeletions
