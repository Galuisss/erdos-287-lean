import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.QuotientOverlapArithmetic
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientTail

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

noncomputable def Region.quotientOverlap {ι : Type*} (R : Region ι) (e : ℕ) : Finset Index :=
  R.domain.filter fun z => z.2.2.1 ≠ z.2.2.2 ∧
    e ∣ R.labelValue z (false, true) ∧ e ∣ R.labelValue z (true, true)

theorem Region.quotientOverlap_card {ι : Type*} (R : Region ι) (e : ℕ)
    (he : 0 < e) (hea : e.Coprime R.root.natAbs) :
    ((R.quotientOverlap e).card : ℝ) ≤ 10000 * R.volume / (e : ℝ) ^ 2 := by
  have hM := R.M_nonneg
  have hV := R.V_nonneg
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  let Z := max (R.lowerN false + R.lengthN false) (R.lowerN true + R.lengthN true)
  have hZ : (Z : ℝ) ≤ 8 * R.V := by
    exact_mod_cast max_le (R.n_end_upper false) (R.n_end_upper true)
  let second := fun (s n₁ : ℕ) => (R.nBox true).filter (fun n₂ : ℕ =>
    (n₂ : ZMod (s * e)) = (n₁ : ZMod (s * e)) ∧ n₂ ≠ n₁)
  let roots := fun (s n₁ : ℕ) => (Finset.Icc 1 R.uMax).filter (fun u : ℕ =>
    ((u * n₁ : ℕ) : ZMod (s * e)) = (R.root : ZMod (s * e)))
  let B : Finset Index := R.moduli.sigma fun s => (R.nBox false).sigma fun n₁ =>
    (second s n₁).sigma fun _ => roots s n₁
  have hc : (R.quotientOverlap e).card ≤ B.card := by
    let f : Index → Index := fun z => ⟨z.2.1, z.2.2.1, z.2.2.2, z.1⟩
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have hd := Finset.mem_filter.mp hz
      have hu := Finset.mem_sigma.mp hd.1
      have hs := Finset.mem_sigma.mp hu.2
      have hn := Finset.mem_sigma.mp hs.2
      have : NeZero (z.2.1 * e) := ⟨(Nat.mul_pos (R.moduli_pos hs.1) he).ne'⟩
      have hn₁ := Finset.mem_filter.mp hn.1
      have hn₂ := Finset.mem_filter.mp hn.2
      have hq₁ : e ∣ (((z.1 : ℤ) * z.2.2.1 - R.root) / z.2.1).natAbs := by
        simpa [Region.labelValue, Region.factorValue, Index.column, dispersionValue] using hd.2.2.1
      have hq₂ : e ∣ (((z.1 : ℤ) * z.2.2.2 - R.root) / z.2.1).natAbs := by
        simpa [Region.labelValue, Region.factorValue, Index.column, dispersionValue] using hd.2.2.2
      exact Finset.mem_sigma.mpr ⟨hs.1, Finset.mem_sigma.mpr ⟨hn₁.1,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hn₂.1,
          quotient_overlap_residue _ _ _ _ _ _ (Finset.mem_filter.mp hs.1).2 hea hn₁.2 hn₂.2 hq₁ hq₂,
          hd.2.1.symm⟩, Finset.mem_filter.mpr ⟨hu.1,
            quotient_divisor_congruence _ _ _ _ _ hn₁.2 hq₁⟩⟩⟩⟩
    · intro a ha b hb heq
      have hh := congrArg (fun z : Index => (⟨z.2.2.2, z.1, z.2.1, z.2.2.1⟩ : Index)) heq
      simpa only [f] using hh
  have hfirst (n₁ : ℕ) (hn₁ : n₁ ∈ R.nBox false) : 0 < n₁ ∧ n₁ ≤ Z := by
    have hh := Finset.mem_Ioc.mp hn₁
    exact ⟨by omega, hh.2.trans (le_max_left _ _)⟩
  have hsecond (s n₁ : ℕ) (hs : s ∈ R.moduli) (hn₁ : n₁ ∈ R.nBox false) :
      ((second s n₁).card : ℝ) ≤ 8 * R.V / ((s : ℝ) * e) := by
    have : NeZero (s * e) := ⟨(Nat.mul_pos (R.moduli_pos hs) he).ne'⟩
    have hh := offdiagonal_residue_card (R.lowerN true) (R.lengthN true) (s * e) n₁ Z
      (hfirst n₁ hn₁).1 (hfirst n₁ hn₁).2 (le_max_right _ _)
    exact (by simpa only [second, Region.nBox, Nat.cast_mul] using hh : ((second s n₁).card : ℝ) ≤
      (Z : ℝ) / ((s : ℝ) * e)).trans (div_le_div_of_nonneg_right hZ (by positivity))
  have hroot (s n₁ n₂ : ℕ) (hs : s ∈ R.moduli) (hn₁ : n₁ ∈ R.nBox false)
      (hn₂ : n₂ ∈ second s n₁) :
      ((roots s n₁).card : ℝ) ≤ 16 * R.M / ((s : ℝ) * e) := by
    have hspos := R.moduli_pos hs
    have : NeZero (s * e) := ⟨(Nat.mul_pos hspos he).ne'⟩
    have hunit := unit_intCast_mul_modulus_coprime R.root s e (Finset.mem_filter.mp hs).2 hea
    have hh := product_congruence_card 0 R.uMax (s * e) n₁ R.root hunit
    have heq : roots s n₁ = (Finset.Ioc 0 (0 + R.uMax)).filter (fun u : ℕ =>
        ((n₁ * u : ℕ) : ZMod (s * e)) = (R.root : ZMod (s * e))) := by
      ext u
      simp only [roots, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_add]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨by omega, h₂⟩, by simpa only [Nat.mul_comm] using h₃⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨by omega, h₂⟩, by simpa only [Nat.mul_comm] using h₃⟩
    have hn₂' := Finset.mem_filter.mp hn₂
    have hn₂Z : n₂ ≤ Z := (Finset.mem_Ioc.mp hn₂'.1).2.trans (le_max_right _ _)
    have hmod := (ZMod.natCast_eq_natCast_iff n₂ n₁ (s * e)).mp hn₂'.2.1
    have hqZ := modulus_le_endpoint_of_ne n₁ n₂ (s * e) Z (hfirst n₁ hn₁).2 hn₂Z hn₂'.2.2.symm hmod.symm
    have hqM : (s : ℝ) * e ≤ 8 * R.M :=
      (by exact_mod_cast hqZ : (s : ℝ) * e ≤ Z).trans (hZ.trans (mul_le_mul_of_nonneg_left R.V_le_M (by norm_num)))
    have hq0 : 0 < (s : ℝ) * e := mul_pos (by exact_mod_cast hspos) heR
    have hround : 1 ≤ 8 * R.M / ((s : ℝ) * e) := (le_div_iff₀ hq0).mpr (by simpa using hqM)
    rw [heq]
    have hb : (R.uMax : ℝ) / ((s : ℝ) * e) + 1 ≤ 16 * R.M / ((s : ℝ) * e) := by
      have ht := div_le_div_of_nonneg_right R.u_range hq0.le
      simp only [mul_div_assoc] at ht hround ⊢
      linarith only [ht, hround]
    exact (by simpa only [Nat.cast_mul] using hh :
      (((Finset.Ioc 0 (0 + R.uMax)).filter (fun u : ℕ =>
        ((n₁ * u : ℕ) : ZMod (s * e)) = (R.root : ZMod (s * e)))).card : ℝ) ≤
        (R.uMax : ℝ) / ((s : ℝ) * e) + 1).trans hb
  calc
    _ ≤ (B.card : ℝ) := by exact_mod_cast hc
    _ = ∑ s ∈ R.moduli, ∑ n₁ ∈ R.nBox false, ∑ n₂ ∈ second s n₁, ((roots s n₁).card : ℝ) := by
      simp only [B, Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ s ∈ R.moduli, ∑ _n₁ ∈ R.nBox false,
        (8 * R.V / ((s : ℝ) * e)) * (16 * R.M / ((s : ℝ) * e)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply Finset.sum_le_sum
      intro n₁ hn₁
      calc
        _ ≤ ∑ _n₂ ∈ second s n₁, 16 * R.M / ((s : ℝ) * e) :=
          Finset.sum_le_sum (fun n₂ hn₂ => hroot s n₁ n₂ hs hn₁ hn₂)
        _ = ((second s n₁).card : ℝ) * (16 * R.M / ((s : ℝ) * e)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hsecond s n₁ hs hn₁) (by positivity)
    _ ≤ (8 * R.V) * ∑ s ∈ R.moduli,
        (8 * R.V / ((s : ℝ) * e)) * (16 * R.M / ((s : ℝ) * e)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_right (R.nBox_card false) (by positivity))
    _ = (1024 * R.M * R.V ^ 2 / (e : ℝ) ^ 2) *
        (∑ s ∈ R.moduli, (1 : ℝ) / (s : ℝ) ^ 2) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ ≤ (1024 * R.M * R.V ^ 2 / (e : ℝ) ^ 2) * (8 / R.S) :=
      mul_le_mul_of_nonneg_left R.moduli_inv_sq_sum (by positivity)
    _ ≤ 10000 * R.volume / (e : ℝ) ^ 2 := by
      have hh : 0 ≤ R.volume / (e : ℝ) ^ 2 := div_nonneg R.volume_nonneg (sq_nonneg _)
      have heq : (1024 * R.M * R.V ^ 2 / (e : ℝ) ^ 2) * (8 / R.S) = 8192 * (R.volume / (e : ℝ) ^ 2) := by
        unfold Region.volume
        ring
      rw [heq, mul_div_assoc]
      linarith only [hh]

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
