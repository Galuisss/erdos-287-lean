/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.PrimeGapsLib.
Authors: Axiom Math

Modified for Erdős 287: arbitrary affine slopes and interval endpoints; the
rounding bound adapts PrimeGapsTheory/Sieve/S1/CRT.lean's finite count proof.
-/
import Erdos287.SieveWeights.FiniteCRT
import Erdos287.SieveWeights.Weights

/-! CRT reduction and explicit rounding error for the actual affine sieve forms. -/

open scoped BigOperators Finset

namespace Erdos287.MaynardSieve

/-- A slope coprime to the modulus gives exactly one affine root class. -/
theorem exists_affine_residue (a q : ℕ) (haq : a.Coprime q) :
    ∃ r : ℤ, ∀ n : ℤ, (q : ℤ) ∣ (a : ℤ) * n + 1 ↔ n ≡ r [ZMOD q] := by
  obtain ⟨u, v, huv⟩ := haq.isCoprime
  refine ⟨-u, fun n => ?_⟩
  rw [Int.modEq_iff_dvd, show -u - n = -(n + u) by ring, dvd_neg]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨u * z + v * n, ?_⟩
    linear_combination u * hz - n * huv
  · rintro ⟨z, hz⟩
    refine ⟨(a : ℤ) * z + v, ?_⟩
    linear_combination (a : ℤ) * hz - huv

/-- Pairwise coprimality of the base modulus and all coordinate moduli. -/
def CoprimeModuli {k : ℕ} (W : ℕ) (q : Fin k → ℕ) : Prop :=
  Pairwise (Function.onFun Nat.Coprime (Fin.cons W q : Fin (k + 1) → ℕ))

/-- Complete affine CRT, including the base residue modulo `W`. -/
theorem exists_affine_crt {k : ℕ} (a q : Fin k → ℕ) (W v : ℕ)
    (ha : ∀ i, (a i).Coprime (q i)) (hpc : CoprimeModuli W q) :
    ∃ r : ℤ, ∀ n : ℤ,
      (n ≡ (v : ℤ) [ZMOD W] ∧ ∀ i, (q i : ℤ) ∣ (a i : ℤ) * n + 1) ↔
        n ≡ r [ZMOD (W * ∏ i, q i : ℕ)] := by
  classical
  choose c hc using fun i => exists_affine_residue (a i) (q i) (ha i)
  let M : Fin (k + 1) → ℤ := fun j => ((Fin.cons W q : Fin (k + 1) → ℕ) j : ℕ)
  let R : Fin (k + 1) → ℤ := Fin.cons (v : ℤ) c
  obtain ⟨r, hr⟩ := Int.crt_equiv Finset.univ M R (fun i _ j _ hij =>
    Nat.isCoprime_iff_coprime.mpr (hpc hij))
  refine ⟨r, fun n => ?_⟩
  have hprod : (∏ j, M j) = (W * ∏ i, q i : ℕ) := by
    simp only [M, ← Nat.cast_prod, Fin.prod_cons, Nat.cast_mul]
  rw [← hprod, ← hr n]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨h0, hn⟩ j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact h0
    · exact (hc i n).mp (hn i)
  · intro h
    exact ⟨h 0, fun i => (hc i n).mpr (h i.succ)⟩

/-- Rounding a single residue count on `(L,U]` costs at most one. -/
theorem residueCount_error (L U q r : ℤ) (hLU : L ≤ U) (hq : 0 < q) :
    |(#{n ∈ Finset.Ioc L U | n ≡ r [ZMOD q]} : ℝ) -
      ((U : ℝ) - L) / q| ≤ 1 := by
  classical
  have hcount : #{n ∈ Finset.Ioc L U | n ≡ r [ZMOD q]} =
      #(Finset.Ioc ⌊((L - r : ℤ) : ℚ) / q⌋ ⌊((U - r : ℤ) : ℚ) / q⌋) := by
    have h := Int.Ioc_filter_modEq_card L U hq r
    rw [← Int.toNat_eq_max] at h
    rw [Int.card_Ioc]
    push_cast at h ⊢
    exact_mod_cast h
  rw [hcount]
  let A : ℝ := ((L : ℝ) - r) / q
  let B : ℝ := ((U : ℝ) - r) / q
  have ecA : ⌊((L - r : ℤ) : ℚ) / q⌋ = ⌊A⌋ := by
    rw [← Rat.floor_cast (α := ℝ) (((L - r : ℤ) : ℚ) / q)]
    congr 1
    dsimp [A]
    push_cast
    ring
  have ecB : ⌊((U - r : ℤ) : ℚ) / q⌋ = ⌊B⌋ := by
    rw [← Rat.floor_cast (α := ℝ) (((U - r : ℤ) : ℚ) / q)]
    congr 1
    dsimp [B]
    push_cast
    ring
  have hAB : A ≤ B := by dsimp [A, B]; gcongr
  have hfd : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_le_floor hAB
  have hcard : (#(Finset.Ioc ⌊A⌋ ⌊B⌋) : ℝ) = (⌊B⌋ : ℝ) - ⌊A⌋ := by
    rw [Int.card_Ioc]
    exact_mod_cast Int.toNat_of_nonneg (show (0 : ℤ) ≤ ⌊B⌋ - ⌊A⌋ by omega)
  have hBA : ((U : ℝ) - L) / q = B - A := by dsimp [A, B]; ring
  rw [ecA, ecB, hcard, hBA, abs_le]
  have ha := Int.floor_le A
  have hb := Int.floor_le B
  have ha' := Int.lt_floor_add_one A
  have hb' := Int.lt_floor_add_one B
  constructor <;> linarith

/-- Simultaneous affine divisor count on an integer interval. -/
noncomputable def intCount {k : ℕ} (a q : Fin k → ℕ) (W v : ℕ) (L U : ℤ) : ℕ := by
  classical
  exact #{n ∈ Finset.Ioc L U | n ≡ (v : ℤ) [ZMOD W] ∧
    ∀ i, (q i : ℤ) ∣ (a i : ℤ) * n + 1}

/-- The affine CRT count has an explicit error bounded by one on every integer interval. -/
theorem intCount_error {k : ℕ} (a q : Fin k → ℕ) (W v : ℕ) (L U : ℤ)
    (hLU : L ≤ U) (hW : 0 < W) (hq : ∀ i, 0 < q i)
    (ha : ∀ i, (a i).Coprime (q i)) (hpc : CoprimeModuli W q) :
    |(intCount a q W v L U : ℝ) - ((U : ℝ) - L) / (W * ∏ i, q i : ℕ)| ≤ 1 := by
  classical
  obtain ⟨r, hr⟩ := exists_affine_crt a q W v ha hpc
  have heq : intCount a q W v L U =
      #{n ∈ Finset.Ioc L U | n ≡ r [ZMOD (W * ∏ i, q i : ℕ)]} := by
    unfold intCount
    exact congrArg Finset.card (Finset.filter_congr fun n _ => hr n)
  rw [heq]
  exact_mod_cast residueCount_error L U (W * ∏ i, q i : ℕ) r hLU
    (by exact_mod_cast Nat.mul_pos hW (Finset.prod_pos fun i _ => hq i))

/-- The natural-window pair count agrees with the integer CRT count. -/
theorem pairCount_eq_intCount {k : ℕ} (a d e : Fin k → ℕ) (W v L U : ℕ) :
    pairCount a (Finset.Ioc L U) (fun n => n ≡ v [MOD W]) d e =
      intCount a (fun i => Nat.lcm (d i) (e i)) W v L U := by
  classical
  have hwindow : Finset.Ioc (L : ℤ) (U : ℤ) = (Finset.Ioc L U).map Nat.castEmbedding := by
    ext z
    simp only [Finset.mem_Ioc, Finset.mem_map, Nat.castEmbedding_apply]
    constructor
    · intro hz
      lift z to ℕ using (by omega)
      exact ⟨z, by exact_mod_cast hz, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact_mod_cast hn
  unfold pairCount intCount
  rw [hwindow, Finset.filter_map, Finset.card_map]
  congr 1
  ext n
  simp only [Finset.mem_filter, Function.comp_apply, Nat.castEmbedding_apply, Int.natCast_modEq_iff,
    show ∀ i, (a i : ℤ) * (n : ℤ) + 1 = (affineForm a i n : ℕ) by
      intro i; simp only [affineForm, Nat.cast_add, Nat.cast_mul, Nat.cast_one],
    Int.natCast_dvd_natCast]

/-- CRT rounding for the support-pair count in the finite zero-prime expansion. -/
theorem pairCount_error {k : ℕ} (a d e : Fin k → ℕ) (W v L U : ℕ)
    (hLU : L ≤ U) (hW : 0 < W) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (ha : ∀ i, (a i).Coprime (Nat.lcm (d i) (e i)))
    (hpc : CoprimeModuli W (fun i => Nat.lcm (d i) (e i))) :
    |(pairCount a (Finset.Ioc L U) (fun n => n ≡ v [MOD W]) d e : ℝ) -
      ((U : ℝ) - L) / (W * ∏ i, Nat.lcm (d i) (e i) : ℕ)| ≤ 1 := by
  rw [pairCount_eq_intCount]
  simpa only [Int.cast_natCast] using intCount_error a (fun i => Nat.lcm (d i) (e i)) W v L U
    (by exact_mod_cast hLU) hW (fun i => Nat.lcm_pos (hd i) (he i)) ha hpc

/-- The same CRT residue gives the complete weighted count, for every finite window and test. -/
theorem exists_pairSum_residue {k : ℕ} (a d e : Fin k → ℕ) (W v : ℕ)
    (ha : ∀ i, (a i).Coprime (Nat.lcm (d i) (e i)))
    (hpc : CoprimeModuli W (fun i => Nat.lcm (d i) (e i))) :
    ∃ r : ℤ, ∀ (T : Finset ℕ) (f : ℕ → ℝ),
      pairSum a T (fun n => n ≡ v [MOD W]) f d e =
        ∑ n ∈ T, if (n : ℤ) ≡ r [ZMOD (W * ∏ i, Nat.lcm (d i) (e i) : ℕ)]
          then f n else 0 := by
  classical
  obtain ⟨r, hr⟩ := exists_affine_crt a (fun i => Nat.lcm (d i) (e i)) W v ha hpc
  refine ⟨r, fun T f => ?_⟩
  unfold pairSum
  apply Finset.sum_congr rfl
  intro n _
  have hn : (n ≡ v [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ affineForm a i n) ↔
      (n : ℤ) ≡ r [ZMOD (W * ∏ i, Nat.lcm (d i) (e i) : ℕ)] := by
    have hcast : ∀ i, (a i : ℤ) * (n : ℤ) + 1 = (affineForm a i n : ℤ) := by
      intro i; simp only [affineForm, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    simpa only [hcast, Int.natCast_modEq_iff, Int.natCast_dvd_natCast] using hr (n : ℤ)
  simp only [hn]

/-- Any common divisor of two affine forms divides the difference of their slopes. -/
theorem dvd_slope_sub (a b n p : ℕ) (ha : p ∣ a * n + 1) (hb : p ∣ b * n + 1) :
    (p : ℤ) ∣ (a : ℤ) - b := by
  have ha' : (p : ℤ) ∣ (a : ℤ) * n + 1 := by exact_mod_cast ha
  have hb' : (p : ℤ) ∣ (b : ℤ) * n + 1 := by exact_mod_cast hb
  convert dvd_sub (dvd_mul_of_dvd_right hb' (a : ℤ))
    (dvd_mul_of_dvd_right ha' (b : ℤ)) using 1; ring

/-- Incompatible overlapping coordinate moduli contribute exactly zero. -/
theorem pairCount_eq_zero_of_slope {k : ℕ} (a d e : Fin k → ℕ)
    (T : Finset ℕ) (P : ℕ → Prop) (i j : Fin k) (p : ℕ)
    (hpi : p ∣ Nat.lcm (d i) (e i)) (hpj : p ∣ Nat.lcm (d j) (e j))
    (hbad : ¬(p : ℤ) ∣ (a i : ℤ) - a j) : pairCount a T P d e = 0 := by
  classical
  apply pairCount_eq_zero
  intro n _ hn
  exact hbad (dvd_slope_sub (a i) (a j) n p (hpi.trans (hn.2 i)) (hpj.trans (hn.2 j)))

/-- An incompatible overlap with the base residue also contributes exactly zero. -/
theorem pairCount_eq_zero_of_base {k : ℕ} (a d e : Fin k → ℕ)
    (T : Finset ℕ) (W v : ℕ) (i : Fin k) (p : ℕ)
    (hpW : p ∣ W) (hpi : p ∣ Nat.lcm (d i) (e i))
    (hbad : ¬p ∣ affineForm a i v) :
    pairCount a T (fun n => n ≡ v [MOD W]) d e = 0 := by
  classical
  apply pairCount_eq_zero
  intro n _ hn
  have hform : affineForm a i n ≡ affineForm a i v [MOD p] :=
    ((hn.1.of_dvd hpW).mul_left (a i)).add_right 1
  exact hbad (Nat.modEq_zero_iff_dvd.mp
    (hform.symm.trans (Nat.modEq_zero_iff_dvd.mpr (hpi.trans (hn.2 i)))))

end Erdos287.MaynardSieve
