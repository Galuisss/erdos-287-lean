import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.RootProfiles
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossClassCount

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

theorem product_congruence_zmod_card (N Y q u : ℕ) [NeZero q] (c : ZMod q) (hc : IsUnit c) :
    (((Finset.Ioc N (N + Y)).filter (fun n : ℕ => ((u * n : ℕ) : ZMod q) = c)).card : ℝ) ≤
      (Y : ℝ) / q + 1 := by
  have hh := product_congruence_card N Y q u (c.val : ℤ)
    (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hc)
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hh

noncomputable def Region.fixedRootDomain {ι : Type*} (R : Region ι) (e : ℕ)
    (c₁ c₂ : ∀ s : ℕ, ZMod (s * e)) : Finset Index :=
  R.domain.filter fun z => ((z.1 * z.2.2.1 : ℕ) : ZMod (z.2.1 * e)) = c₁ z.2.1 ∧
    ((z.1 * z.2.2.2 : ℕ) : ZMod (z.2.1 * e)) = c₂ z.2.1

theorem Region.fixedRootDomain_card {ι : Type*} (R : Region ι) (e : ℕ) (he : 0 < e)
    (c₁ c₂ : ∀ s : ℕ, ZMod (s * e))
    (hc₁ : ∀ s ∈ R.moduli, IsUnit (c₁ s))
    (hgeom : ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M) :
    ((R.fixedRootDomain e c₁ c₂).card : ℝ) ≤
      10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e) := by
  have hM := R.M_nonneg
  have hV := R.V_nonneg
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  let second := fun (s n₁ : ℕ) => (R.nBox true).filter (fun n₂ : ℕ =>
    (n₂ : ZMod (s * e)) = c₂ s * (c₁ s)⁻¹ * (n₁ : ZMod (s * e)))
  let roots := fun (s n₁ : ℕ) => (Finset.Icc 1 R.uMax).filter (fun u : ℕ =>
    ((u * n₁ : ℕ) : ZMod (s * e)) = c₁ s)
  let B : Finset Index := R.moduli.sigma fun s => (R.nBox false).sigma fun n₁ =>
    (second s n₁).sigma fun _ => roots s n₁
  have hcard : (R.fixedRootDomain e c₁ c₂).card ≤ B.card := by
    let f : Index → Index := fun z => ⟨z.2.1, z.2.2.1, z.2.2.2, z.1⟩
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have hd := Finset.mem_filter.mp hz
      have hu := Finset.mem_sigma.mp hd.1
      have hs := Finset.mem_sigma.mp hu.2
      have hn := Finset.mem_sigma.mp hs.2
      have hm : (z.2.2.2 : ZMod (z.2.1 * e)) * c₁ z.2.1 =
          c₂ z.2.1 * (z.2.2.1 : ZMod (z.2.1 * e)) := by
        rw [← hd.2.1, ← hd.2.2]
        push_cast
        ring
      have hr : (z.2.2.2 : ZMod (z.2.1 * e)) =
          c₂ z.2.1 * (c₁ z.2.1)⁻¹ * z.2.2.1 := by
        calc
          _ = ((z.2.2.2 : ZMod (z.2.1 * e)) * c₁ z.2.1) * (c₁ z.2.1)⁻¹ := by
            rw [mul_assoc, ZMod.mul_inv_of_unit _ (hc₁ _ hs.1), mul_one]
          _ = _ := by rw [hm]; ring
      exact Finset.mem_sigma.mpr ⟨hs.1, Finset.mem_sigma.mpr
        ⟨(Finset.mem_filter.mp hn.1).1, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn.2).1, hr⟩,
            Finset.mem_filter.mpr ⟨hu.1, hd.2.1⟩⟩⟩⟩
    · intro a ha b hb heq
      have hh := congrArg (fun z : Index => (⟨z.2.2.2, z.1, z.2.1, z.2.2.1⟩ : Index)) heq
      simpa only [f] using hh
  have hsecond (s n₁ : ℕ) (hs : s ∈ R.moduli) :
      ((second s n₁).card : ℝ) ≤ 8 * R.V / ((s : ℝ) * e) + 1 := by
    have : NeZero (s * e) := ⟨(Nat.mul_pos (R.moduli_pos hs) he).ne'⟩
    have hh := ProgressionDivisors.progression_divisor_card (R.lowerN true) (R.lengthN true)
      (s * e) 1 (c₂ s * (c₁ s)⁻¹ * (n₁ : ZMod (s * e)))
    have ht : ((second s n₁).card : ℝ) ≤ (R.lengthN true : ℝ) / ((s : ℝ) * e) + 1 := by
      calc
        _ ≤ (((R.lengthN true / (s * e) : ℕ) : ℝ) + 1) := by exact_mod_cast (by simpa [second, Region.nBox] using hh)
        _ ≤ _ := by
          have hd := add_le_add
            (Nat.cast_div_le : ((R.lengthN true / (s * e) : ℕ) : ℝ) ≤ (R.lengthN true : ℝ) / (s * e : ℕ))
            (le_refl (1 : ℝ))
          simpa only [Nat.cast_mul] using hd
    have hlen : (R.lengthN true : ℝ) ≤ 8 * R.V :=
      (by exact_mod_cast Nat.le_add_left (R.lengthN true) (R.lowerN true) :
        (R.lengthN true : ℝ) ≤ (R.lowerN true + R.lengthN true : ℕ)).trans (R.n_end_upper true)
    exact ht.trans (add_le_add (div_le_div_of_nonneg_right hlen (by positivity)) le_rfl)
  have hroot (s n₁ : ℕ) (hs : s ∈ R.moduli) :
      ((roots s n₁).card : ℝ) ≤ 9 * R.M / ((s : ℝ) * e) := by
    have hspos := R.moduli_pos hs
    have : NeZero (s * e) := ⟨(Nat.mul_pos hspos he).ne'⟩
    have hh := product_congruence_zmod_card 0 R.uMax (s * e) n₁ (c₁ s) (hc₁ s hs)
    have heq : roots s n₁ = (Finset.Ioc 0 (0 + R.uMax)).filter (fun u : ℕ =>
        ((n₁ * u : ℕ) : ZMod (s * e)) = c₁ s) := by
      ext u
      simp only [roots, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_add]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨by omega, h₂⟩, by simpa only [Nat.mul_comm] using h₃⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨⟨by omega, h₂⟩, by simpa only [Nat.mul_comm] using h₃⟩
    have hq0 : 0 < (s : ℝ) * e := mul_pos (by exact_mod_cast hspos) heR
    have hround : 1 ≤ R.M / ((s : ℝ) * e) := (le_div_iff₀ hq0).mpr (by simpa using hgeom s hs)
    rw [heq]
    have hb : (R.uMax : ℝ) / ((s : ℝ) * e) + 1 ≤ 9 * R.M / ((s : ℝ) * e) := by
      have ht := div_le_div_of_nonneg_right R.u_range hq0.le
      simp only [mul_div_assoc] at ht ⊢
      linarith only [ht, hround]
    exact (by simpa only [Nat.cast_mul] using hh :
      (((Finset.Ioc 0 (0 + R.uMax)).filter (fun u : ℕ =>
        ((n₁ * u : ℕ) : ZMod (s * e)) = c₁ s)).card : ℝ) ≤
        (R.uMax : ℝ) / ((s : ℝ) * e) + 1).trans hb
  have hcount : ((R.fixedRootDomain e c₁ c₂).card : ℝ) ≤ (8 * R.V) *
      ∑ s ∈ R.moduli, (8 * R.V / ((s : ℝ) * e) + 1) * (9 * R.M / ((s : ℝ) * e)) := by
    calc
      _ ≤ (B.card : ℝ) := by exact_mod_cast hcard
      _ = ∑ s ∈ R.moduli, ∑ n₁ ∈ R.nBox false, ∑ _n₂ ∈ second s n₁, ((roots s n₁).card : ℝ) := by
        simp only [B, Finset.card_sigma, Nat.cast_sum]
      _ ≤ ∑ s ∈ R.moduli, ∑ _n₁ ∈ R.nBox false,
          (8 * R.V / ((s : ℝ) * e) + 1) * (9 * R.M / ((s : ℝ) * e)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro n₁ hn₁
        calc
          _ ≤ ∑ _n₂ ∈ second s n₁, 9 * R.M / ((s : ℝ) * e) :=
            Finset.sum_le_sum (fun _ _ => hroot s n₁ hs)
          _ = ((second s n₁).card : ℝ) * (9 * R.M / ((s : ℝ) * e)) := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (hsecond s n₁ hs) (by positivity)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        exact Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_right (R.nBox_card false) (by positivity))
  have hinner : (∑ s ∈ R.moduli,
      (8 * R.V / ((s : ℝ) * e) + 1) * (9 * R.M / ((s : ℝ) * e))) ≤
      576 * R.M * R.V / (R.S * (e : ℝ) ^ 2) + 288 * R.M / e := by
    calc
      _ = (72 * R.M * R.V / (e : ℝ) ^ 2) * (∑ s ∈ R.moduli, (1 : ℝ) / (s : ℝ) ^ 2) +
          (9 * R.M / e) * (∑ s ∈ R.moduli, (1 : ℝ) / s) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s hs
        ring
      _ ≤ (72 * R.M * R.V / (e : ℝ) ^ 2) * (8 / R.S) + (9 * R.M / e) * 32 :=
        add_le_add (mul_le_mul_of_nonneg_left R.moduli_inv_sq_sum (by positivity))
          (mul_le_mul_of_nonneg_left R.moduli_inv_sum (by positivity))
      _ = _ := by ring
  calc
    _ ≤ (8 * R.V) * (576 * R.M * R.V / (R.S * (e : ℝ) ^ 2) + 288 * R.M / e) :=
      hcount.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
    _ = 4608 * (R.volume / (e : ℝ) ^ 2) + 2304 * (R.M * R.V / e) := by unfold Region.volume; ring
    _ ≤ _ := by
      have hh := div_nonneg R.volume_nonneg (sq_nonneg (e : ℝ))
      have ht := div_nonneg (mul_nonneg hM hV) heR.le
      linarith only [hh, ht]

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
