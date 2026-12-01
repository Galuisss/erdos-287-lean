/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

The integral comparison follows TauCeti's Gamma1.UpperTriCosets and
Gamma1.CoprimeCosets at eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
module

public import Erdos287.TauCetiPort.Hecke.PrimeFactor
public import Erdos287.TauCetiPort.Hecke.Representatives

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer SpectralGap DoubleCoset
open scoped MatrixGroups Pointwise

noncomputable section

lemma integral_matrix_of_real_left_eq {p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (δ : SL(2, ℤ)) (he : realEmbedding δ * integralSL hp A hA = integralSL hp B hB) :
    (δ : Matrix (Fin 2) (Fin 2) ℤ) * A = B := by
  have hm := integralSL_matrix_eq hp B A hB hA 1 δ (by simpa using he.symm)
  simpa using hm.symm

lemma upperReal_coset_injective {N p : ℕ} (hp : 0 < p) :
    Function.Injective fun j : Fin p =>
      MulOpposite.op (upperReal hp (j : ℕ)) • (realGamma0 N : Set SL(2, ℝ)) := by
  letI : NeZero p := ⟨hp.ne'⟩
  intro j k h
  obtain ⟨δ, -, hδ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff (realGamma0 N)).mp h)
  have he : realEmbedding δ * upperReal hp (j : ℕ) = upperReal hp (k : ℕ) := by
    rw [hδ]
    group
  have hm := integral_matrix_of_real_left_eq hp (upperMatrix p (j : ℕ)) (upperMatrix p (k : ℕ))
    (det_upperMatrix p _) (det_upperMatrix p _) δ he
  have h00 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 0 0) hm
  have h01 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 0 1) hm
  simp [upperMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  rw [h00, one_mul] at h01
  have hdvd : (p : ℤ) ∣ (k : ℕ) - (j : ℕ) :=
    ⟨δ 0 1, by linear_combination -h01⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at hz
  have hval := congrArg ZMod.val (sub_eq_zero.mp hz)
  apply Fin.val_injective
  simpa only [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt k.isLt] using hval.symm

lemma upperReal_coset_ne_dilation {N p : ℕ} (hp : 1 < p) (j : Fin p) :
    MulOpposite.op (upperReal (by omega : 0 < p) (j : ℕ)) • (realGamma0 N : Set SL(2, ℝ)) ≠
      MulOpposite.op (widthDilation (by omega : 0 < p)) • (realGamma0 N : Set SL(2, ℝ)) := by
  intro h
  have hp0 : 0 < p := by omega
  obtain ⟨δ, -, hδ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff (realGamma0 N)).mp h)
  have he : realEmbedding δ * upperReal hp0 (j : ℕ) = widthDilation hp0 := by
    rw [hδ]
    group
  rw [← integralSL_diagMatrix hp0] at he
  have hm := integral_matrix_of_real_left_eq hp0 (upperMatrix p (j : ℕ)) (diagMatrix p)
    (det_upperMatrix p _) (det_diagMatrix p) δ he
  have h10 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 1 0) hm
  have h11 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 1 1) hm
  simp [upperMatrix, diagMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h10 h11
  rw [h10, zero_mul, zero_add] at h11
  have hdvd : (p : ℤ) ∣ 1 := ⟨δ 1 1, by simpa [mul_comm] using h11.symm⟩
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) hdvd
  omega

/-- The standard good-prime real representatives give exactly `p+1` distinct right cosets. -/
theorem primeReal_coset_injective {N p : ℕ} (hp : p.Prime) :
    Function.Injective fun i : Option (Fin p) =>
      MulOpposite.op (primeReal hp.pos i) • (realGamma0 N : Set SL(2, ℝ)) := by
  rintro (_ | j) (_ | k) h
  · rfl
  · exact (upperReal_coset_ne_dilation hp.one_lt k h.symm).elim
  · exact (upperReal_coset_ne_dilation hp.one_lt j h).elim
  · exact congrArg some (upperReal_coset_injective hp.pos h)

theorem levelIndex_card_of_prime {N p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    Nat.card (LevelIndex N p) = p + 1 := by
  obtain ⟨φ, hφ, -⟩ := exists_bijective_coset_eq (realGamma0 N) (realGamma0 N)
    (widthDilation hp.pos) (dilationRep hp.pos)
    (dilation_doubleCoset_eq_iUnion hp.pos) (dilationRep_coset_injective hp.pos)
  obtain ⟨ψ, hψ, -⟩ := exists_bijective_coset_eq (realGamma0 N) (realGamma0 N)
    (widthDilation hp.pos) (primeReal hp.pos)
    (prime_doubleCoset_eq_iUnion hp hpN) (primeReal_coset_injective hp)
  calc
    _ = Nat.card (RightIndex (realGamma0 N) (realGamma0 N) (widthDilation hp.pos)) :=
      Nat.card_congr (Equiv.ofBijective φ hφ)
    _ = Nat.card (Option (Fin p)) := (Nat.card_congr (Equiv.ofBijective ψ hψ)).symm
    _ = _ := by simp [Nat.card_eq_fintype_card, add_comm]

/-- The actual double-coset sum has its standard upper-half-plane formula. -/
theorem dilation_tsum_eq_prime_sum {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hpN : p.Coprime N)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ h ∈ realGamma0 N, ∀ z, f (h • z) = f z) (z : UpperHalfPlane) :
    ∑' q : LevelIndex N p, f (dilationRep hp.pos q • z) =
      f (widthDilation hp.pos • z) + ∑ j : Fin p, f (upperReal hp.pos (j : ℕ) • z) := by
  rw [dilation_tsum_eq_of_rightCosets hN hp.pos (primeReal hp.pos)
    (prime_doubleCoset_eq_iUnion hp hpN) (primeReal_coset_injective hp) f hf z]
  simp [primeReal, Fintype.sum_option]

end

end Erdos287.TauCetiPort.Hecke
