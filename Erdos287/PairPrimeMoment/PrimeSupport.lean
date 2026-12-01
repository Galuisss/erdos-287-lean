import Erdos287.PairPrimeMoment.Scales
import Erdos287.SinglePrimeMoment.SmallJointWeight

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients MaynardSieve

theorem extendDivisor_dvd_iff {k m n : ℕ} (A : IntegerTemplate k) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (d : Fin n → ℕ) (r : ℕ) :
    (∀ i, extendDivisor e d i ∣ A.primeForm i r) ↔ ∀ j, d j ∣ A.primeForm (e (.inr j)) r := by
  constructor
  · intro h j
    simpa only [extendDivisor_retained] using h (e (.inr j))
  · intro h i
    obtain ⟨u, rfl⟩ := e.surjective i
    cases u with
    | inl b => simp only [extendDivisor_marked, one_dvd]
    | inr j => simpa only [extendDivisor_retained] using h j

set_option backward.isDefEq.respectTransparency false in
theorem divisorSum_eq_retained_at_pair_primes {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) (r : ℕ)
    (hp : (A.primeForm (e (.inl 0)) r).Prime) (hq : (A.primeForm (e (.inl 1)) r).Prime)
    (hpN : N ^ δ < A.primeForm (e (.inl 0)) r) (hqN : N ^ δ < A.primeForm (e (.inl 1)) r) :
    divisorSum A.primeSlopes (coefficients k h δ N hh hN) r =
      retainedDivisorSum A e (markedCoefficients e (coefficients k h δ N hh hN)) r := by
  classical
  symm
  unfold retainedDivisorSum divisorSum
  simp only [IntegerTemplate.affineForm_primeSlopes]
  apply Finset.sum_bij (fun d _ ↦ extendDivisor e d)
  · intro d hd
    obtain ⟨hds, hdd⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨(markedCoefficients_mem_support e _ d).mp hds,
      (extendDivisor_dvd_iff A e d r).mpr hdd⟩
  · intro d hd f hf heq
    exact extendDivisor_injective e heq
  · intro d hd
    obtain ⟨hds, hdd⟩ := Finset.mem_filter.mp hd
    have hi0 := marked_divisor_eq_one hh hN hds (e (.inl 0)) hp hpN (hdd _)
    have hi1 := marked_divisor_eq_one hh hN hds (e (.inl 1)) hq hqN (hdd _)
    have himarked : ∀ b : Fin 2, d (e (.inl b)) = 1 := Fin.forall_fin_two.mpr ⟨hi0, hi1⟩
    let f := fun j ↦ d (e (.inr j))
    have hext : extendDivisor e f = d := by
      funext i
      obtain ⟨u, rfl⟩ := e.surjective i
      cases u with
      | inl b => simpa only [extendDivisor_marked] using (himarked b).symm
      | inr j => simp only [extendDivisor_retained]; rfl
    refine ⟨f, Finset.mem_filter.mpr ⟨?_, fun j ↦ hdd _⟩, hext⟩
    rw [markedCoefficients_mem_support, hext]
    exact hds
  · intro d _
    exact markedCoefficients_apply e _ d

theorem jointSmall_weight_eq_original_at_pair_primes {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ) {h δ a N : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) (r : ℕ)
    (hp : (A.primeForm (e (.inl 0)) r).Prime) (hq : (A.primeForm (e (.inl 1)) r).Prime)
    (hpN : N ^ δ < A.primeForm (e (.inl 0)) r) (hqN : N ^ δ < A.primeForm (e (.inl 1)) r)
    (hyq : y < A.primeForm (e (.inl 1)) r) :
    A.maynardWeight (jointSmallCoefficients e W y h δ a N hh ha hN) r =
      A.maynardWeight (coefficients k h δ N hh hN) r := by
  rw [jointSmall_maynardWeight_factorization A e W y h δ a N hh ha hN r,
    smallPrimeSquareWeight_prime hq hyq ha N, mul_one,
    ← divisorSum_eq_retained_at_pair_primes A e hh hN r hp hq hpN hqN]
  rfl

attribute [local irreducible] sieveDimension M26

theorem sieveJointSmall_weight_eq_original_at_pair_primes_M26 {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {r : ℕ} (hr : N ≤ r)
    (hp : (A.primeForm (e (.inl 0)) r).Prime) (hq : (A.primeForm (e (.inl 1)) r).Prime) :
    A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r =
      A.maynardWeight (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) r := by
  have hN1 := one_lt_of_M26_quarter_le hN
  have hylt : (rhoPrimeCutoff N : ℝ) < N := by
    have hy := (rhoPrimeCutoff_large_M26 hN).2
    exact hy.trans ((Real.rpow_lt_rpow_of_exponent_lt hN1
      (by norm_num : (1 / (10 : ℝ) ^ 18) < 1)).trans_eq (Real.rpow_one N))
  have hqgt : N < (A.primeForm (e (.inl 1)) r : ℝ) :=
    hr.trans_lt (by exact_mod_cast primeForm_gt_variable A (e (.inl 1)) r)
  exact jointSmall_weight_eq_original_at_pair_primes A e _ _ sieveKernelH_pos (by norm_num [sieveDelta]) hN1 r hp hq
    (primeForm_gt_support_scale A _ hN1 (by norm_num [sieveDelta]) hr)
    (primeForm_gt_support_scale A _ hN1 (by norm_num [sieveDelta]) hr)
    (by exact_mod_cast hylt.trans hqgt)

end

end Erdos287.PairPrimeMoment
