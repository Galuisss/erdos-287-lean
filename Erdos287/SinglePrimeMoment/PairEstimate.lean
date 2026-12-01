import Erdos287.SinglePrimeMoment.AffineImage
import Erdos287.SinglePrimeMoment.PrimePowers

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients MaynardSieve

/-- The complete individual progression error, including prime powers. -/
def primeProgressionError (T : ℝ) : ℝ :=
  1000000000000 * T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2 +
    2 * Real.sqrt T * Real.log T

theorem thetaProgression_Ioc_error {q : ℕ} [NeZero q] (b : ℕ) (hb : b.Coprime q)
    (X Y : ℕ) (hXY : X ≤ Y) (hX : Real.exp 128 ≤ (X : ℝ)) (hq : q ≤ X) :
    |(∑ p ∈ Finset.Ioc X Y, if p ≡ b [MOD q] ∧ p.Prime then Real.log p else 0) -
      ((Y : ℝ) - X) / q.totient| ≤ primeProgressionError X + primeProgressionError Y := by
  have hdiff : (∑ p ∈ Finset.Ioc X Y, if p ≡ b [MOD q] ∧ p.Prime then Real.log p else 0) =
      thetaProgression Y q b - thetaProgression X q b := by
    have ht := Finset.sum_Ioc_consecutive (fun p ↦ if p ≡ b [MOD q] ∧ p.Prime then Real.log p else 0)
      (Nat.zero_le X) hXY
    change thetaProgression X q b + _ = thetaProgression Y q b at ht
    linarith
  rw [hdiff]
  have hY : Real.exp 128 ≤ (Y : ℝ) := hX.trans (by exact_mod_cast hXY)
  have hx := thetaProgression_error_bound b hb X hX hq
  have hy := thetaProgression_error_bound b hb Y hY (hq.trans hXY)
  dsimp only [primeProgressionError]
  calc
    _ = |(thetaProgression Y q b - (Y : ℝ) / q.totient) -
        (thetaProgression X q b - (X : ℝ) / q.totient)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans ((add_le_add hy hx).trans_eq (by ring))

/-- The exact prime progression obtained from a compatible divisor pair. -/
theorem pairSum_eq_prime_progression {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (d e : Fin k → ℕ) (L R r : ℕ) (f : ℕ → ℝ)
    (hr : ∀ n : ℕ,
      (n ≡ 0 [MOD preSieveModulus U A.modulus] ∧ ∀ j, Nat.lcm (d j) (e j) ∣ A.primeForm j n) ↔
        n ≡ r [MOD divisorModulus A U d e]) :
    pairSum A.primeSlopes (Finset.Ioc L R)
      (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus])
      (fun n ↦ if (A.primeForm i n).Prime then f (A.primeForm i n) else 0) d e =
      ∑ p ∈ Finset.Ioc (A.primeForm i L) (A.primeForm i R),
        if p ≡ A.primeForm i r [MOD primeModulus A U i d e] ∧ p.Prime then f p else 0 := by
  classical
  have ht := affine_progression_prime_sum (A.primeSlopes i) (divisorModulus A U d e) r L R
    (A.primeSlopes_pos i) f
  simp only [Finset.sum_filter] at ht
  convert ht using 1
  · unfold pairSum
    apply Finset.sum_congr rfl
    intro n _
    have hn := hr n
    simp only [affineForm, IntegerTemplate.primeForm, IntegerTemplate.primeSlopes] at hn ⊢
    simp only [hn]
    congr 1
  · apply Finset.sum_congr rfl
    intro p _
    change (if p ≡ A.primeSlopes i * r + 1 [MOD A.primeSlopes i * divisorModulus A U d e] ∧ p.Prime
      then f p else 0) = _
    split_ifs <;> simp_all

/-- The prime main density after deleting the marked divisor coordinate. -/
def primePairDensity {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (d e : Fin k → ℕ) : ℝ := by
  classical
  exact if CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (d j) (e j)) ∧
      ∀ j, (A.primeSlopes j).Coprime (Nat.lcm (d j) (e j))
    then 1 / ((preSieveModulus U A.modulus).totient * ∏ j, (Nat.lcm (d j) (e j)).totient : ℕ) else 0

/-- Every positive marked support pair has its actual reduced-prime main term. -/
theorem pairLogPrimeSum_error {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (d e : Fin k → ℕ) (L R : ℕ) (hLR : L ≤ R)
    (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j) (hdi : d i = 1) (hei : e i = 1)
    (hL : Real.exp 128 ≤ (A.primeForm i L : ℝ))
    (hQ : primeModulus A U i d e ≤ A.primeForm i L) :
    |pairSum A.primeSlopes (Finset.Ioc L R)
        (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus])
        (fun n ↦ if (A.primeForm i n).Prime then Real.log (A.primeForm i n) else 0) d e -
      ((R : ℝ) - L) * primePairDensity A U d e| ≤
      primeProgressionError (A.primeForm i L) + primeProgressionError (A.primeForm i R) := by
  classical
  let q := fun j ↦ Nat.lcm (d j) (e j)
  have hpos : ∀ j, 0 < q j := fun j ↦ Nat.lcm_pos (hd j) (he j)
  have hE : 0 ≤ primeProgressionError (A.primeForm i L) + primeProgressionError (A.primeForm i R) := by
    have hLp : 1 ≤ A.primeForm i L := by have := primeForm_gt_variable A i L; omega
    have hRp : 1 ≤ A.primeForm i R := by have := primeForm_gt_variable A i R; omega
    unfold primeProgressionError
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ A.primeForm i L by exact_mod_cast hLp)
    have hr := Real.log_nonneg (show (1 : ℝ) ≤ A.primeForm i R by exact_mod_cast hRp)
    positivity
  unfold primePairDensity
  split_ifs with hc
  · obtain ⟨r, hr⟩ := exists_nat_divisor_residue A U d e hpos hc.2 hc.1
    have hroot := (hr r).mpr (Nat.ModEq.refl r)
    have hb := prime_residue_coprime A U i d e hdi hei hroot.1 hroot.2
    have hQpos : 0 < primeModulus A U i d e :=
      Nat.mul_pos (A.primeSlopes_pos i) (Nat.mul_pos (preSieveModulus_pos _ _)
        (Finset.prod_pos fun j _ ↦ hpos j))
    let : NeZero (primeModulus A U i d e) := ⟨hQpos.ne'⟩
    rw [pairSum_eq_prime_progression A U i d e L R r (fun p ↦ Real.log p) hr]
    have hform : A.primeForm i L ≤ A.primeForm i R := by
      change A.primeSlopes i * L + 1 ≤ A.primeSlopes i * R + 1
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
    have ht := thetaProgression_Ioc_error (A.primeForm i r) hb _ _ hform hL hQ
    convert ht using 2
    rw [primeModulus_totient A U i d e hc.1]
    have ha : (A.primeSlopes i : ℝ) ≠ 0 := by exact_mod_cast (A.primeSlopes_pos i).ne'
    simp only [IntegerTemplate.primeForm, IntegerTemplate.primeSlopes, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_prod]
    simp only [IntegerTemplate.primeSlopes] at ha
    field_simp
    ring
  · have hz : pairSum A.primeSlopes (Finset.Ioc L R)
        (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus])
        (fun n ↦ if (A.primeForm i n).Prime then Real.log (A.primeForm i n) else 0) d e = 0 := by
      unfold pairSum
      apply Finset.sum_eq_zero
      intro n _
      split_ifs with hn
      · exact (hc ⟨A.coprimeModuli_of_divisors hn.1 _ hn.2,
          fun j ↦ A.slope_coprime_of_divisor j (hn.2 j)⟩).elim
      · rfl
    simpa only [hz, mul_zero, sub_zero, abs_zero] using hE

end

end Erdos287.SinglePrimeMoment
