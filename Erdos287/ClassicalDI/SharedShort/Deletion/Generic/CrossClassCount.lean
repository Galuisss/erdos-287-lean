import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientCount

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem interval_modEq_card (A : Finset ℕ) (U q : ℕ)
    (hA : A ⊆ Finset.Icc 1 U)
    (hmod : ∀ u ∈ A, ∀ v ∈ A, u ≡ v [MOD q]) :
    (A.card : ℝ) ≤ (U : ℝ) / q + 1 := by
  have hc : A.card ≤ (Finset.range (U / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun u => u / q)
    · intro u hu
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Finset.mem_Icc.mp (hA hu)).2))
    · intro u hu v hv he
      have hm := hmod u hu v hv
      have h₁ := Nat.mod_add_div u q
      have h₂ := Nat.mod_add_div v q
      change u / q = v / q at he
      rw [he, hm] at h₁
      omega
  calc
    _ ≤ ((U / q : ℕ) : ℝ) + 1 := by exact_mod_cast (by simpa using hc)
    _ ≤ _ := add_le_add Nat.cast_div_le le_rfl

theorem Region.cross_class_card {ι : Type*} (R : Region ι) (T : Finset Index)
    (hT : T ⊆ R.domain) (p : ℕ) (hp : p.Prime)
    (hfirst : ∀ z ∈ T, p ∣ z.2.2.1)
    (hclass : ∀ z ∈ T, ∀ z' ∈ T, z.2.1 = z'.2.1 → z.2.2.1 = z'.2.2.1 →
      z.2.2.2 = z'.2.2.2 → z.1 ≡ z'.1 [MOD z.2.1 * p])
    (hgeom : 64 * R.S * R.V ≤ R.M) :
    (T.card : ℝ) ≤ 10000 * R.volume / (p : ℝ) ^ 2 := by
  have hM := R.M_nonneg
  have hV := R.V_nonneg
  have hS := R.S_pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let first := (R.nBox false).filter (fun n => p ∣ n)
  let second := fun (s n₁ : ℕ) => (R.nBox true).filter
    (fun n₂ : ℕ => (n₂ : ZMod s) = (n₁ : ZMod s))
  let roots := fun (s n₁ n₂ : ℕ) => (Finset.Icc 1 R.uMax).filter
    (fun u : ℕ => (⟨u, s, n₁, n₂⟩ : Index) ∈ T)
  let B : Finset Index := R.moduli.sigma fun s => first.sigma fun n₁ =>
    (second s n₁).sigma fun n₂ => roots s n₁ n₂
  have hc : T.card ≤ B.card := by
    let f : Index → Index := fun z => ⟨z.2.1, z.2.2.1, z.2.2.2, z.1⟩
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have hu := Finset.mem_sigma.mp (hT hz)
      have hs := Finset.mem_sigma.mp hu.2
      have hn := Finset.mem_sigma.mp hs.2
      have : NeZero z.2.1 := ⟨(R.moduli_pos hs.1).ne'⟩
      have hn₁ := Finset.mem_filter.mp hn.1
      have hn₂ := Finset.mem_filter.mp hn.2
      exact Finset.mem_sigma.mpr ⟨hs.1, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨hn₁.1, hfirst z hz⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨hn₂.1, two_progressions_residue _ _ _ _ _
            (Finset.mem_filter.mp hs.1).2 hn₁.2 hn₂.2⟩, Finset.mem_filter.mpr ⟨hu.1, hz⟩⟩⟩⟩
    · intro a ha b hb he
      have hh := congrArg (fun z : Index => (⟨z.2.2.2, z.1, z.2.1, z.2.2.1⟩ : Index)) he
      simpa only [f] using hh
  have hsecond (s n₁ : ℕ) (hs : s ∈ R.moduli) :
      ((second s n₁).card : ℝ) ≤ 8 * R.V / s + 1 := by
    have : NeZero s := ⟨(R.moduli_pos hs).ne'⟩
    have hh := ProgressionDivisors.progression_divisor_card (R.lowerN true) (R.lengthN true)
      s 1 (n₁ : ZMod s)
    have hcard : ((second s n₁).card : ℝ) ≤ ((R.lengthN true : ℝ) / s) + 1 := by
      calc
        _ ≤ (((R.lengthN true / s : ℕ) : ℝ) + 1) := by exact_mod_cast (by simpa [second, Region.nBox] using hh)
        _ ≤ _ := add_le_add Nat.cast_div_le le_rfl
    have hlen : (R.lengthN true : ℝ) ≤ 8 * R.V :=
      (by exact_mod_cast Nat.le_add_left (R.lengthN true) (R.lowerN true) :
        (R.lengthN true : ℝ) ≤ (R.lowerN true + R.lengthN true : ℕ)).trans (R.n_end_upper true)
    exact hcard.trans (add_le_add (div_le_div_of_nonneg_right hlen (Nat.cast_nonneg _)) le_rfl)
  have hroot (s n₁ n₂ : ℕ) (hs : s ∈ R.moduli) (hn₁ : n₁ ∈ first) :
      ((roots s n₁ n₂).card : ℝ) ≤ 9 * R.M / ((s : ℝ) * p) := by
    have hspos := R.moduli_pos hs
    have hmod : ∀ u ∈ roots s n₁ n₂, ∀ v ∈ roots s n₁ n₂, u ≡ v [MOD s * p] := by
      intro u hu v hv
      exact hclass _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2 rfl rfl rfl
    have hh := interval_modEq_card (roots s n₁ n₂) R.uMax (s * p) (Finset.filter_subset _ _) hmod
    have hpn₁ := Finset.mem_filter.mp hn₁
    have hinterval := Finset.mem_Ioc.mp hpn₁.1
    have hpV : (p : ℝ) ≤ 8 * R.V := by
      have hnpos : 0 < n₁ := by omega
      exact (by exact_mod_cast Nat.le_of_dvd hnpos hpn₁.2 : (p : ℝ) ≤ n₁).trans
        ((by exact_mod_cast hinterval.2 : (n₁ : ℝ) ≤ (R.lowerN false + R.lengthN false : ℕ)).trans
          (R.n_end_upper false))
    have hsS : (s : ℝ) ≤ 8 * R.S :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2 :
        (s : ℝ) ≤ R.sMax).trans R.s_upper
    have hsp : (s : ℝ) * p ≤ R.M := by
      have ht := mul_le_mul hsS hpV hpR.le (by positivity : 0 ≤ 8 * R.S)
      nlinarith only [ht, hgeom]
    have hsp0 : 0 < (s : ℝ) * p := mul_pos (by exact_mod_cast hspos) hpR
    have hround : 1 ≤ R.M / ((s : ℝ) * p) := (le_div_iff₀ hsp0).mpr (by simpa using hsp)
    have hb : ((R.uMax : ℝ) / ((s : ℝ) * p)) + 1 ≤ 9 * R.M / ((s : ℝ) * p) := by
      have ht := div_le_div_of_nonneg_right R.u_range hsp0.le
      simp only [mul_div_assoc] at ht ⊢
      linarith only [ht, hround]
    exact (by simpa only [Nat.cast_mul] using hh :
      ((roots s n₁ n₂).card : ℝ) ≤ (R.uMax : ℝ) / ((s : ℝ) * p) + 1).trans hb
  have hcount : (T.card : ℝ) ≤
      (8 * R.V / p) * ∑ s ∈ R.moduli, (8 * R.V / s + 1) * (9 * R.M / ((s : ℝ) * p)) := by
    calc
      _ ≤ (B.card : ℝ) := by exact_mod_cast hc
      _ = ∑ s ∈ R.moduli, ∑ n₁ ∈ first, ∑ n₂ ∈ second s n₁, ((roots s n₁ n₂).card : ℝ) := by
        simp only [B, Finset.card_sigma, Nat.cast_sum]
      _ ≤ ∑ s ∈ R.moduli, ∑ _n₁ ∈ first, (8 * R.V / s + 1) * (9 * R.M / ((s : ℝ) * p)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro n₁ hn₁
        calc
          _ ≤ ∑ _n₂ ∈ second s n₁, 9 * R.M / ((s : ℝ) * p) :=
            Finset.sum_le_sum (fun n₂ _ => hroot s n₁ n₂ hs hn₁)
          _ = ((second s n₁).card : ℝ) * (9 * R.M / ((s : ℝ) * p)) := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (hsecond s n₁ hs) (by positivity)
      _ = (first.card : ℝ) * ∑ s ∈ R.moduli,
          (8 * R.V / s + 1) * (9 * R.M / ((s : ℝ) * p)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (R.nBox_multiples_card p hp.pos)
        (Finset.sum_nonneg (fun _ _ => by positivity))
  have hinner : (∑ s ∈ R.moduli, (8 * R.V / s + 1) * (9 * R.M / ((s : ℝ) * p))) ≤
      576 * R.M * R.V / (R.S * p) + 288 * R.M / p := by
    calc
      _ = (72 * R.M * R.V / p) * (∑ s ∈ R.moduli, (1 : ℝ) / (s : ℝ) ^ 2) +
          (9 * R.M / p) * (∑ s ∈ R.moduli, (1 : ℝ) / s) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s hs
        ring
      _ ≤ (72 * R.M * R.V / p) * (8 / R.S) + (9 * R.M / p) * 32 :=
        add_le_add (mul_le_mul_of_nonneg_left R.moduli_inv_sq_sum (by positivity))
          (mul_le_mul_of_nonneg_left R.moduli_inv_sum (by positivity))
      _ = _ := by ring
  have hMV : R.M * R.V ≤ R.volume := by
    unfold Region.volume
    apply (le_div_iff₀ hS).mpr
    have ht := mul_le_mul_of_nonneg_left R.S_le_V (mul_nonneg hM hV)
    nlinarith only [ht]
  calc
    _ ≤ (8 * R.V / p) * (576 * R.M * R.V / (R.S * p) + 288 * R.M / p) :=
      hcount.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
    _ = 4608 * R.volume / (p : ℝ) ^ 2 + 2304 * (R.M * R.V / (p : ℝ) ^ 2) := by
      unfold Region.volume
      ring
    _ ≤ 10000 * R.volume / (p : ℝ) ^ 2 := by
      have hh := div_le_div_of_nonneg_right hMV (sq_nonneg (p : ℝ))
      have ht := div_nonneg R.volume_nonneg (sq_nonneg (p : ℝ))
      simp only [mul_div_assoc] at hh ht ⊢
      linarith only [hh, ht]

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
