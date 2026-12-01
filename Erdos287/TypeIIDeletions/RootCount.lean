import Erdos287.TypeIIDeletions.LabelProduct
import Mathlib.Data.Nat.Squarefree

namespace Erdos287.TypeIIDeletions

open scoped Classical

noncomputable def unitAffineRoots {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (e : ℕ) [NeZero e] : Finset (ZMod e) :=
  Finset.univ.filter fun c => IsUnit c ∧ ∏ j ∈ J, ((A j : ZMod e) * c + (B j : ZMod e)) = 0

theorem unitAffineRoots_prime_card {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (p : ℕ) (hp : p.Prime) [NeZero p] (hA : ∀ j ∈ J, ¬p ∣ A j) :
    (unitAffineRoots J A B p).card ≤ J.card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let r := fun j => -((A j : ZMod p)⁻¹ * (B j : ZMod p))
  have hs : unitAffineRoots J A B p ⊆ J.image r := by
    intro c hc
    have hh := (Finset.mem_filter.mp hc).2.2
    obtain ⟨j, hj, hroot⟩ := Finset.prod_eq_zero_iff.mp hh
    have hunit := (ZMod.isUnit_iff_coprime (A j) p).mpr (hp.coprime_iff_not_dvd.mpr (hA j hj)).symm
    have ht := congrArg (fun z : ZMod p => (A j : ZMod p)⁻¹ * z) hroot
    simp only [mul_add, ← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul, mul_zero] at ht
    exact Finset.mem_image.mpr ⟨j, hj, (eq_neg_of_add_eq_zero_left ht).symm⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem zmod_prime_coordinates_injective (e : ℕ) [NeZero e] (he : Squarefree e) :
    Function.Injective (fun c : ZMod e => fun p : {p : ℕ // p ∈ e.primeFactors} =>
      (c.val : ZMod p.1)) := by
  intro a b hab
  let D : ℕ := ((b.val : ℤ) - a.val).natAbs
  have hd : e ∣ D := by
    by_cases hD : D = 0
    · rw [hD]; exact dvd_zero _
    rw [← Nat.prod_primeFactors_of_squarefree he, Nat.prod_primeFactors_dvd_iff hD]
    intro p hp
    have heq := congrFun hab ⟨p, hp⟩
    have hm := (ZMod.natCast_eq_natCast_iff a.val b.val p).mp heq
    have hpD : p ∣ D := Int.natCast_dvd.mp hm.dvd
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hpD, hD⟩
  have hm : a.val ≡ b.val [MOD e] := Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hd)
  have hh := (ZMod.natCast_eq_natCast_iff a.val b.val e).mpr hm
  simpa only [ZMod.natCast_zmod_val] using hh

theorem unitAffineRoots_reduce {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (e p : ℕ) [NeZero e] [NeZero p] (hp : p ∣ e) {c : ZMod e}
    (hc : c ∈ unitAffineRoots J A B e) : (c.val : ZMod p) ∈ unitAffineRoots J A B p := by
  have h := (Finset.mem_filter.mp hc).2
  let f : ZMod e →+* ZMod p := ZMod.castHom hp (ZMod p)
  have heq : f c = (c.val : ZMod p) := by
    have hh := congrArg f (ZMod.natCast_zmod_val c)
    simpa only [map_natCast] using hh.symm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [← heq]
    exact h.1.map f
  · have hh := congrArg f h.2
    simpa only [map_prod, map_add, map_mul, map_natCast, map_intCast, map_zero, heq] using hh

theorem unitAffineRoots_squarefree_card {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (e : ℕ) [NeZero e] (he : Squarefree e) (hA : ∀ j ∈ J, (A j).Coprime e) :
    (unitAffineRoots J A B e).card ≤ J.card ^ omega e := by
  classical
  let P := {p : ℕ // p ∈ e.primeFactors}
  have hprime (p : P) : p.1.Prime := (Nat.mem_primeFactors.mp p.2).1
  let : ∀ p : P, NeZero p.1 := fun p => ⟨(hprime p).ne_zero⟩
  let E := Fintype.piFinset (fun p : P => unitAffineRoots J A B p.1)
  have hc : (unitAffineRoots J A B e).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun c : ZMod e => fun p : P => (c.val : ZMod p.1))
    · intro c hc
      exact Fintype.mem_piFinset.mpr (fun p => unitAffineRoots_reduce J A B e p.1
        (Nat.mem_primeFactors.mp p.2).2.1 hc)
    · exact fun a _ b _ hab => zmod_prime_coordinates_injective e he hab
  calc
    _ ≤ E.card := hc
    _ = ∏ p : P, (unitAffineRoots J A B p.1).card := Fintype.card_piFinset _
    _ ≤ ∏ _p : P, J.card := Finset.prod_le_prod (fun p _ =>
      unitAffineRoots_prime_card J A B p.1 (hprime p) (fun j hj =>
        (hprime p).coprime_iff_not_dvd.mp ((hA j hj).of_dvd_right (Nat.mem_primeFactors.mp p.2).2.1).symm))
    _ = _ := by simp [omega, P]

end Erdos287.TypeIIDeletions
