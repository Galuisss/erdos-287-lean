import Erdos287.RootDistributionReduction
import Erdos287.WeightedBV

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients MaynardSieve

def addSiftingDivisor {k : ℕ} (d : Fin k → ℕ) (j : Fin k) (q : ℕ) : Fin k → ℕ :=
  Function.update d j (Nat.lcm (d j) q)

theorem addSiftingDivisor_pos {k : ℕ} (d : Fin k → ℕ) (j : Fin k) {q : ℕ}
    (hd : ∀ i, 0 < d i) (hq : 0 < q) : ∀ i, 0 < addSiftingDivisor d j q i := by
  intro i
  by_cases hij : i = j
  · subst i; simpa only [addSiftingDivisor, Function.update_self] using Nat.lcm_pos (hd j) hq
  · simpa only [addSiftingDivisor, Function.update_of_ne hij] using hd i

theorem addSiftingDivisor_root_iff {k : ℕ} (A : IntegerTemplate k)
    (d f : Fin k → ℕ) (j : Fin k) (q r : ℕ) :
    (∀ i, Nat.lcm (addSiftingDivisor d j q i) (f i) ∣ A.primeForm i r) ↔
      q ∣ A.primeForm j r ∧ ∀ i, Nat.lcm (d i) (f i) ∣ A.primeForm i r := by
  constructor
  · intro h
    have hj := h j
    simp only [addSiftingDivisor, Function.update_self, Nat.lcm_dvd_iff] at hj
    refine ⟨hj.1.2, fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst i; exact Nat.lcm_dvd hj.1.1 hj.2
    · simpa only [addSiftingDivisor, Function.update_of_ne hij] using h i
  · rintro ⟨hq, hd⟩ i
    by_cases hij : i = j
    · subst i
      simp only [addSiftingDivisor, Function.update_self, Nat.lcm_dvd_iff]
      exact ⟨⟨(Nat.lcm_dvd_iff.mp (hd j)).1, hq⟩, (Nat.lcm_dvd_iff.mp (hd j)).2⟩
    · simpa only [addSiftingDivisor, Function.update_of_ne hij] using hd i

theorem addSiftingDivisor_lcm_product_le {k : ℕ} (d f : Fin k → ℕ) (j : Fin k) {q : ℕ}
    (hd : ∀ i, 0 < d i) (hf : ∀ i, 0 < f i) (hq : 0 < q) :
    (∏ i, Nat.lcm (addSiftingDivisor d j q i) (f i)) ≤ q * ∏ i, Nat.lcm (d i) (f i) := by
  classical
  let g := fun i ↦ Nat.lcm (d i) (f i)
  have harray : (fun i ↦ Nat.lcm (addSiftingDivisor d j q i) (f i)) =
      Function.update g j (Nat.lcm q (g j)) := by
    funext i
    by_cases hij : i = j
    · subst i
      simp only [addSiftingDivisor, Function.update_self, g]
      rw [Nat.lcm_comm (d j) q, Nat.lcm_assoc]
    · simp only [addSiftingDivisor, Function.update_of_ne hij]; rfl
  have hsplit : (∏ i : Fin k, g i) = g j * ∏ i ∈ (Finset.univ : Finset (Fin k)) \ {j}, g i := by
    have ht := Finset.prod_sdiff (f := g) (show ({j} : Finset (Fin k)) ⊆ Finset.univ by simp)
    simpa only [Finset.prod_singleton, mul_comm] using ht.symm
  rw [harray, Finset.prod_update_of_mem (Finset.mem_univ j)]
  calc
    _ ≤ (q * g j) * ∏ i ∈ (Finset.univ : Finset (Fin k)) \ {j}, g i :=
      Nat.mul_le_mul_right _ (Nat.lcm_le_mul hq (Nat.lcm_pos (hd j) (hf j)))
    _ = _ := by rw [hsplit]; ring

theorem addSiftingDivisor_primeModulus_le {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (d f : Fin k → ℕ) (i j : Fin k) {q : ℕ}
    (hd : ∀ a, 0 < d a) (hf : ∀ a, 0 < f a) (hq : 0 < q) :
    primeModulus A U i (addSiftingDivisor d j q) f ≤ q * primeModulus A U i d f := by
  have ht := Nat.mul_le_mul_left (A.primeSlopes i * preSieveModulus U A.modulus)
    (addSiftingDivisor_lcm_product_le d f j hd hf hq)
  unfold primeModulus divisorModulus
  nlinarith only [ht]

theorem siftingDivisor_dvd_primeModulus {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (d f : Fin k → ℕ) (i j : Fin k) (q : ℕ) :
    q ∣ primeModulus A U i (addSiftingDivisor d j q) f := by
  have hj : q ∣ Nat.lcm (addSiftingDivisor d j q j) (f j) := by
    simp only [addSiftingDivisor, Function.update_self]
    exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hp := hj.trans (Finset.dvd_prod_of_mem (fun a ↦ Nat.lcm (addSiftingDivisor d j q a) (f a)) (Finset.mem_univ j))
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _

attribute [local irreducible] sieveDimension M26

theorem divisorRootCount_eq_merged_pairSum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (L R q : ℕ) (d f : Fin sieveDimension → ℕ) :
    divisorRootCount A e L R q d f =
      pairSum A.primeSlopes (Finset.Ioc L R)
        (fun r ↦ r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus])
        (A.primeIndicator (e (.inl 0))) (addSiftingDivisor d (e (.inl 1)) q) f := by
  classical
  unfold divisorRootCount pairSum
  apply Finset.sum_congr rfl
  intro r hr
  simp only [IntegerTemplate.affineForm_primeSlopes, addSiftingDivisor_root_iff, and_assoc]

theorem joint_primeModulus_base_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d f : Fin sieveDimension → ℕ}
    (hd : d ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support)
    (hf : f ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support) (i : Fin sieveDimension) :
    (primeModulus A (preSieveCutoff sieveDimension) i d f : ℝ) ≤ N ^ (2 / 1000 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le hN
  obtain ⟨hdp, hdprod, _⟩ := sieve_jointSmallCoefficients_support e _ _ hN1 hd
  obtain ⟨hfp, hfprod, _⟩ := sieve_jointSmallCoefficients_support e _ _ hN1 hf
  have hprod := lcm_product_le_support_product d f hdp hfp
  have hfixed := fixed_scale_M26 A hD hN
  have hiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hk : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hD0 : (0 : ℝ) ≤ A.modulus := by positivity
  have hW0 : (0 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by positivity
  have hDW : (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus ≤ N ^ (1 / 1000 : ℝ) := by
    have hc := mul_le_mul_of_nonneg_right hk (mul_nonneg hD0 hW0)
    nlinarith only [hfixed, hc, mul_nonneg hD0 hW0, show (1 : ℝ) ≤ 10 ^ 100 by norm_num]
  have hiW := (mul_le_mul_of_nonneg_right hiD hW0).trans hDW
  unfold primeModulus divisorModulus
  simp only [Nat.cast_mul, Nat.cast_prod]
  calc
    _ ≤ N ^ (1 / 1000 : ℝ) * (N ^ (sieveDelta + 2 * sieveDelta ^ 2) * N ^ (sieveDelta + 2 * sieveDelta ^ 2)) := by
      rw [← mul_assoc]
      exact mul_le_mul hiW ((by exact_mod_cast hprod : (∏ j, (Nat.lcm (d j) (f j) : ℝ)) ≤
        ((∏ j, d j : ℕ) : ℝ) * ((∏ j, f j : ℕ) : ℝ)).trans
          (mul_le_mul hdprod hfprod (by positivity) (by positivity))) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [sieveDelta])

def bvSiftingLevel (N : ℝ) : ℝ := N ^ (1 / 2 - WeightedBV.bvMargin - 2 / 1000)

/-- This cutoff on the actual sifting divisor places every resulting prime CRT modulus
inside the proved weighted BV range. -/
theorem joint_primeModulus_in_BV_range_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d f : Fin sieveDimension → ℕ}
    (hd : d ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support)
    (hf : f ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support)
    {q : ℕ} (hq : 0 < q) (hlevel : (q : ℝ) ≤ bvSiftingLevel N) :
    (primeModulus A (preSieveCutoff sieveDimension) (e (.inl 0)) (addSiftingDivisor d (e (.inl 1)) q) f : ℝ) ≤
      N ^ (1 / 2 - WeightedBV.bvMargin) := by
  have hN1 := one_lt_of_M26_quarter_le hN
  have hdp := (sieve_jointSmallCoefficients_support e _ _ hN1 hd).1
  have hfp := (sieve_jointSmallCoefficients_support e _ _ hN1 hf).1
  have hmod := addSiftingDivisor_primeModulus_le A (preSieveCutoff sieveDimension) d f
    (e (.inl 0)) (e (.inl 1)) hdp hfp hq
  calc
    _ ≤ (q : ℝ) * primeModulus A (preSieveCutoff sieveDimension) (e (.inl 0)) d f := by exact_mod_cast hmod
    _ ≤ bvSiftingLevel N * N ^ (2 / 1000 : ℝ) := mul_le_mul hlevel
      (joint_primeModulus_base_bound_M26 A e hD hN hd hf _) (by positivity) (by unfold bvSiftingLevel; positivity)
    _ = _ := by
      unfold bvSiftingLevel
      rw [← Real.rpow_add (pos_of_M26_quarter_le hN)]
      congr 1
      ring

end

end Erdos287.PairPrimeMoment
