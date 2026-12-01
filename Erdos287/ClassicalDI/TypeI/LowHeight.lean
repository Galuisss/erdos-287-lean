import Erdos287.ClassicalDI.TypeI.FirstSource
import Erdos287.ClassicalDI.Payment.Exponents

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem relaxedNaturalHeight_payment {x Hnat : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hH0 : 0 ≤ Hnat)
    (hH : Hnat ≤ x ^ (-(99 / 10000 : ℝ))) :
    40 * FirstPoisson.cutoffScale ^ (1000 : ℕ) * Hnat ^ (1000 : ℕ) ≤ x ^ (-9 : ℝ) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  calc
    _ ≤ x ^ (1 / (10 : ℝ) ^ 12) * (x ^ (-(99 / 10000 : ℝ))) ^ (1000 : ℕ) :=
      mul_le_mul (FirstPoisson.firstPoisson_constant_payment hx) (pow_le_pow_left₀ hH0 hH _)
        (by positivity) (by positivity)
    _ = x ^ (1 / (10 : ℝ) ^ 12 - 99 / 10) := by
      rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

theorem firstRootFamily_low_height {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M x : ℝ} (hM : 0 < M) (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hheight : (q : ℝ) / M ≤ x ^ (-(99 / 10000 : ℝ))) :
    ‖∑ a ∈ S, C a * ∑' h : ℤ, FirstPoisson.nonzeroFrequency M q (c a) V β h‖ ≤
      M * (∑ a ∈ S, ‖C a‖) * (∑ v ∈ V, ‖β v‖) * x ^ (-9 : ℝ) := by
  exact (FirstPoisson.firstRootFamily_tsum_bound S C hM q c V β 1000
    (by norm_num [DICutoff.order]) (by omega)).trans
    (mul_le_mul_of_nonneg_left (relaxedNaturalHeight_payment hx (by positivity) hheight) (by positivity))

theorem actualFirstCutoffLabelError_low_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux r : ℕ) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    {M : ℝ} (hM : 0 < M) (V : Finset ℕ) (β : ℕ → ℂ)
    (hheight : (firstLabelModulus A e short aux r : ℝ) / M ≤ N ^ (-(99 / 10000 : ℝ))) :
    ‖actualFirstCutoffLabelError A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f short aux r M V β‖ ≤
      M * N ^ (2 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖) * N ^ (-9 : ℝ) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  rw [actualFirstCutoffLabelError_poisson A e N _ f short aux r hM V β]
  unfold actualFirstNonzeroLabel actualFirstLabelFunctional
  split_ifs with h
  · letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    apply (firstRootFamily_low_height (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
        f aux r h.2.1) hM hN (firstLabelModulus A e short aux r)
      (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
      V β hheight).trans
    have hm := Dispersion.retainedRootWFWeight_l1_bound A preCutoff e hN f hf
      aux r h.1 h.2.1 h.2.2.1 hr hrN
    gcongr
  · simp only [norm_zero]
    positivity

theorem lowNaturalHeight_of_lengths {x q M θ ξ m ε : ℝ}
    (hx : 1 ≤ x) (hM : x ^ m ≤ M) (hq : q ≤ x ^ (θ + ξ + ε))
    (hq0 : 0 ≤ q) (hε : ε ≤ 1 / 100000) (hm : θ + ξ + 1 / 100 < m) :
    q / M ≤ x ^ (-(99 / 10000 : ℝ)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hMp : 0 < x ^ m := Real.rpow_pos_of_pos hx0 _
  calc
    _ ≤ q / x ^ m := div_le_div_of_nonneg_left hq0 hMp hM
    _ ≤ x ^ (θ + ξ + ε) / x ^ m := div_le_div_of_nonneg_right hq hMp.le
    _ = x ^ (θ + ξ + ε - m) := (Real.rpow_sub hx0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

end
end Erdos287.ClassicalDI.TypeI
