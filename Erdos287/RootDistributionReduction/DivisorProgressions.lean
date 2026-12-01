import Erdos287.RootDistributionReduction.DivisorTests

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients MaynardSieve

theorem affine_progression_sum (a Q r L R : ℕ) (ha : 0 < a) (g : ℕ → ℝ) :
    (∑ n ∈ (Finset.Ioc L R).filter (fun n ↦ n ≡ r [MOD Q]), g (a * n + 1)) =
      ∑ m ∈ (Finset.Ioc (a * L + 1) (a * R + 1)).filter
        (fun m ↦ m ≡ a * r + 1 [MOD a * Q]), g m := by
  classical
  rw [← affine_progression_image a Q r L R ha, Finset.sum_image]
  intro n hn m hm hnm
  nlinarith

theorem pairSum_eq_affine_progression {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (d f : Fin k → ℕ) (L R r : ℕ) (g : ℕ → ℝ)
    (hr : ∀ n : ℕ,
      (n ≡ 0 [MOD preSieveModulus U A.modulus] ∧ ∀ j, Nat.lcm (d j) (f j) ∣ A.primeForm j n) ↔
        n ≡ r [MOD divisorModulus A U d f]) :
    pairSum A.primeSlopes (Finset.Ioc L R)
      (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus]) (fun n ↦ g (A.primeForm i n)) d f =
      ∑ m ∈ Finset.Ioc (A.primeForm i L) (A.primeForm i R),
        if m ≡ A.primeForm i r [MOD primeModulus A U i d f] then g m else 0 := by
  classical
  have ht := affine_progression_sum (A.primeSlopes i) (divisorModulus A U d f) r L R
    (A.primeSlopes_pos i) g
  simp only [Finset.sum_filter] at ht
  convert ht using 1
  · unfold pairSum
    apply Finset.sum_congr rfl
    intro n hn
    simp only [IntegerTemplate.affineForm_primeSlopes, hr n]
    rfl
  · rfl

theorem divisorRootTest_eq_merged_pairSum {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (j : Fin k) (T : Finset ℕ) (q : ℕ) (d f : Fin k → ℕ) (g : ℕ → ℝ) :
    divisorRootTest A U j T q d f g =
      pairSum A.primeSlopes T (fun r ↦ r ≡ 0 [MOD preSieveModulus U A.modulus]) g
        (addSiftingDivisor d j q) f := by
  classical
  unfold divisorRootTest pairSum
  apply Finset.sum_congr rfl
  intro r hr
  simp only [IntegerTemplate.affineForm_primeSlopes, addSiftingDivisor_root_iff, and_assoc]

def rootCRTCompatible {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (j : Fin k)
    (d f : Fin k → ℕ) (q : ℕ) : Prop :=
  (∀ l, 0 < Nat.lcm (addSiftingDivisor d j q l) (f l)) ∧
    (∀ l, (A.primeSlopes l).Coprime (Nat.lcm (addSiftingDivisor d j q l) (f l))) ∧
    CoprimeModuli (preSieveModulus U A.modulus) (fun l ↦ Nat.lcm (addSiftingDivisor d j q l) (f l))

def rootCRTResidue {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (j : Fin k)
    (d f : Fin k → ℕ) (q : ℕ) : ℕ := by
  classical
  exact if hc : rootCRTCompatible A U j d f q then
    Classical.choose (exists_nat_divisor_residue A U (addSiftingDivisor d j q) f hc.1 hc.2.1 hc.2.2) else 0

theorem rootCRTResidue_spec {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (j : Fin k)
    (d f : Fin k → ℕ) (q : ℕ) (hc : rootCRTCompatible A U j d f q) (r : ℕ) :
    (r ≡ 0 [MOD preSieveModulus U A.modulus] ∧
      ∀ l, Nat.lcm (addSiftingDivisor d j q l) (f l) ∣ A.primeForm l r) ↔
        r ≡ rootCRTResidue A U j d f q [MOD divisorModulus A U (addSiftingDivisor d j q) f] := by
  classical
  unfold rootCRTResidue
  rw [dite_eq_left hc]
  exact Classical.choose_spec (exists_nat_divisor_residue A U (addSiftingDivisor d j q) f hc.1 hc.2.1 hc.2.2) r

theorem divisorRootTest_eq_zero_of_incompatible {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (j : Fin k)
    (T : Finset ℕ) (q : ℕ) (d f : Fin k → ℕ) (g : ℕ → ℝ)
    (hc : ¬rootCRTCompatible A U j d f q) : divisorRootTest A U j T q d f g = 0 := by
  classical
  rw [divisorRootTest_eq_merged_pairSum]
  unfold pairSum
  apply Finset.sum_eq_zero
  intro r hr
  split_ifs with hroot
  · simp only [IntegerTemplate.affineForm_primeSlopes] at hroot
    have hpos : ∀ l, 0 < Nat.lcm (addSiftingDivisor d j q l) (f l) := fun l ↦
      Nat.pos_of_dvd_of_pos (hroot.2 l) ((Nat.zero_le r).trans_lt (primeForm_gt_variable A l r))
    exact (hc ⟨hpos, fun l ↦ A.slope_coprime_of_divisor l (hroot.2 l), A.coprimeModuli_of_divisors hroot.1 _ hroot.2⟩).elim
  · rfl

/-- Every actual divisor label has one explicit prime-variable CRT class; an
incompatible system contributes zero. The test may be Λ, Λ/log or an HB block. -/
theorem divisorRootTest_eq_progression {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (L R q : ℕ) (d f : Fin k → ℕ) (g : ℕ → ℝ) :
    divisorRootTest A U j (Finset.Ioc L R) q d f (fun r ↦ g (A.primeForm i r)) =
      if rootCRTCompatible A U j d f q then
        ∑ m ∈ Finset.Ioc (A.primeForm i L) (A.primeForm i R),
          if m ≡ A.primeForm i (rootCRTResidue A U j d f q)
            [MOD primeModulus A U i (addSiftingDivisor d j q) f] then g m else 0
      else 0 := by
  classical
  by_cases hc : rootCRTCompatible A U j d f q
  · rw [ite_eq_left hc, divisorRootTest_eq_merged_pairSum]
    exact pairSum_eq_affine_progression A U i _ f L R _ g (rootCRTResidue_spec A U j d f q hc)
  · rw [ite_eq_right hc]
    exact divisorRootTest_eq_zero_of_incompatible A U j _ q d f _ hc

theorem rootCRTResidue_prime_coprime {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (d f : Fin k → ℕ) (q : ℕ) (hij : i ≠ j) (hdi : d i = 1) (hfi : f i = 1)
    (hc : rootCRTCompatible A U j d f q) :
    (A.primeForm i (rootCRTResidue A U j d f q)).Coprime
      (primeModulus A U i (addSiftingDivisor d j q) f) := by
  have hroot := (rootCRTResidue_spec A U j d f q hc _).mpr (Nat.ModEq.refl _)
  apply prime_residue_coprime A U i _ f _ hfi hroot.1 hroot.2
  simpa only [addSiftingDivisor, Function.update_of_ne hij] using hdi

end

end Erdos287.PairPrimeMoment
