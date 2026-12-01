import Erdos287.ClassicalDI.Parameters
import Erdos287.FactorableUpper.Threshold

namespace Erdos287.ClassicalDI.FactorableUpper

noncomputable section
open Finset Erdos287.FactorableUpper
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem smallPrimeConvolution_wellFactorable (S : BoundingSieve) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (w : ArithmeticFunction ℂ) (j : ℕ)
    (hw : DivisorWellFactorable j (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 8)) w) :
    DivisorWellFactorable (j + 3) (N ^ Erdos287.ClassicalDI.bs)
      (w * smallPrimeCoefficient S N) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 : 1 < N := by
    have := one_le_log_of_M26_quarter_le hN
    linarith [Real.log_le_sub_one_of_pos hN0]
  have hE : 1 ≤ N ^ (1 / (10 : ℝ) ^ 8) := Real.one_le_rpow hN1.le (by norm_num)
  have hDE : (N ^ (1 / (10 : ℝ) ^ 8)) ^ 2 ≤ N ^ Erdos287.ClassicalDI.bs := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [Erdos287.ClassicalDI.bs])
  have hlevel : N ^ Erdos287.ClassicalDI.bs / N ^ (1 / (10 : ℝ) ^ 8) =
      N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 8) :=
    (Real.rpow_sub hN0 _ _).symm
  have hw' : DivisorWellFactorable j
      (N ^ Erdos287.ClassicalDI.bs / N ^ (1 / (10 : ℝ) ^ 8)) w := by
    rwa [hlevel]
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    convolve_wellFactorable w (smallPrimeCoefficient S N) hE hDE hw'
      (fun d hd => smallPrimeCoefficient_support_M26 S hN hd)
      (smallPrimeCoefficient_norm_M26 S hN)


private lemma box_dyadic_relation {bs : List BoxFactor} {ps : List ℕ}
    (hbox : List.Forall₂ (fun (b : BoxFactor) (p : ℕ) => b.bound ≤ 2 * (p : ℝ)) bs ps) :
    List.Forall₂ (fun U p => 0 ≤ U ∧ 0 ≤ p ∧ U ≤ 2 * p)
      (bs.map BoxFactor.bound) (ps.map (fun p : ℕ => (p : ℝ))) := by
  induction hbox with
  | nil => exact .nil
  | @cons b p bs ps hb hrest ih =>
    exact .cons ⟨by linarith [b.one_le_bound], Nat.cast_nonneg p, hb⟩ ih

theorem dyadic_margin {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {B : ℕ} (hB : B ≤ 10 ^ 18) :
    (2 : ℝ) ^ (B + 2) * N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7) ≤
      N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 8) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := two_pow_le_log_of_M26_quarter_le (e := 100)
    (by have := threshold_exponent_ge_1024; omega) hN
  have hvbig : (10 : ℝ) ^ 30 ≤ Real.log N := (by norm_num : (10 : ℝ) ^ 30 ≤ 2 ^ 100).trans hv
  have hBcast : (B : ℝ) ≤ (10 : ℝ) ^ 18 := by exact_mod_cast hB
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hconst : (2 : ℝ) ^ (B + 2) ≤ N ^ (9 / (10 : ℝ) ^ 8) := by
    apply Real.le_rpow_of_log_le hN0
    rw [Real.log_pow]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    have hm := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ (B : ℝ) + 2)
    calc
      _ ≤ (B : ℝ) + 2 := by simpa only [mul_one] using hm
      _ ≤ (10 : ℝ) ^ 18 + 2 := by simpa only [add_comm] using add_le_add_right hBcast 2
      _ ≤ _ := by norm_num at hvbig ⊢; linarith
  calc
    _ ≤ N ^ (9 / (10 : ℝ) ^ 8) * N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7) :=
      mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hN0.le _)
    _ = _ := by
      rw [← Real.rpow_add hN0]
      congr 1
      norm_num <;> ring

theorem rosserBox_wellFactorable (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (z : ℕ)
    {ps : List ℕ}
    (hps : ps ∈ Chen.LinearSieve.rosserTerms P z true
      (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)))
    (bs : List BoxFactor)
    (hbox : List.Forall₂ (fun (b : BoxFactor) (p : ℕ) => b.bound ≤ 2 * (p : ℝ)) bs ps) :
    DivisorWellFactorable bs.length
      (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 8)) (boxWeight bs) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 : 1 < N := by
    have := one_le_log_of_M26_quarter_le hN
    linarith [Real.log_le_sub_one_of_pos hN0]
  have hD : 1 < N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7) :=
    Real.one_lt_rpow hN1 (by norm_num [Erdos287.ClassicalDI.bs])
  have hDN : N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7) ≤ N := by
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le
      (by norm_num [Erdos287.ClassicalDI.bs])).trans_eq (Real.rpow_one N)
  have hlen : ps.length ≤ 10 ^ 18 := rosserTerms_length_le P hP z true hD hDN hN1 (10 ^ 18)
    (by norm_num) (by intro p hp; convert hsmall p hp using 1 <;> norm_num) hps
  have hlength := hbox.length_eq
  have hbslen : bs.length ≤ 10 ^ 18 := by omega
  have hrel : List.Forall₂ (fun U p => 0 ≤ U ∧ 0 ≤ p ∧ U ≤ 2 * p)
      (bs.map BoxFactor.bound) (ps.map (fun p : ℕ => (p : ℝ))) := box_dyadic_relation hbox
  have hactual := rosserTerms_capacity P (fun p hp => (hP p hp).two_le) z true _ hps
  have hdyadic := capacityBudget_dyadic hrel (Real.rpow_nonneg hN0.le _) (by norm_num : (0 : ℝ) ≤ 1) hactual
  simp only [List.length_map] at hdyadic
  have hconstant : (2 : ℝ) ^ (bs.length + 1) *
      N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7) ≤
      N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 8) := by
    calc
      _ ≤ (2 : ℝ) ^ (bs.length + 2) * N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
        apply pow_le_pow_right₀ (by norm_num)
        simp
      _ ≤ _ := dyadic_margin (B := bs.length) hN hbslen
  exact boxWeight_wellFactorable bs _ (capacityBudget_mono_level hconstant hdyadic)

theorem rosserBox_smallPrime_wellFactorable (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (z : ℕ)
    {ps : List ℕ}
    (hps : ps ∈ Chen.LinearSieve.rosserTerms P z true
      (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)))
    (bs : List BoxFactor)
    (hbox : List.Forall₂ (fun (b : BoxFactor) (p : ℕ) => b.bound ≤ 2 * (p : ℝ)) bs ps) :
    DivisorWellFactorable (bs.length + 3) (N ^ Erdos287.ClassicalDI.bs)
      (boxWeight bs * smallPrimeCoefficient S N) :=
  smallPrimeConvolution_wellFactorable S hN _ _
    (rosserBox_wellFactorable P hP hN hsmall z hps bs hbox)


end
end Erdos287.ClassicalDI.FactorableUpper
