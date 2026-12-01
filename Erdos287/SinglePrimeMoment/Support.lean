import Erdos287.ZeroMomentMellin

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients

theorem support_coordinate_le {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : d ∈ (coefficients k h δ N hh hN).support) (i : Fin k) :
    (d i : ℝ) ≤ N ^ δ := by
  obtain ⟨hpos, hprod⟩ := coefficients_support hh hN hd
  apply le_trans _ hprod
  exact_mod_cast Finset.single_le_prod (fun j _ ↦ hpos j) (Finset.mem_univ i)

theorem marked_divisor_eq_one {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : d ∈ (coefficients k h δ N hh hN).support) (i : Fin k)
    {p : ℕ} (hp : p.Prime) (hpN : N ^ δ < p) (hdi : d i ∣ p) : d i = 1 := by
  rcases (Nat.dvd_prime hp).mp hdi with hi | hi
  · exact hi
  · have hle := support_coordinate_le hh hN hd i
    rw [hi] at hle
    exact (not_le_of_gt hpN hle).elim

theorem marked_pair_eq_one {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d e : Fin k → ℕ} (hd : d ∈ (coefficients k h δ N hh hN).support)
    (he : e ∈ (coefficients k h δ N hh hN).support) (i : Fin k)
    {p : ℕ} (hp : p.Prime) (hpN : N ^ δ < p) (hde : Nat.lcm (d i) (e i) ∣ p) :
    d i = 1 ∧ e i = 1 :=
  ⟨marked_divisor_eq_one hh hN hd i hp hpN ((Nat.dvd_lcm_left _ _).trans hde),
    marked_divisor_eq_one hh hN he i hp hpN ((Nat.dvd_lcm_right _ _).trans hde)⟩

theorem primeForm_gt_variable {k : ℕ} (A : IntegerTemplate k) (i : Fin k) (n : ℕ) :
    n < A.primeForm i n := by
  have ha := A.primeSlopes_pos i
  change n < A.primeSlopes i * n + 1
  nlinarith

theorem primeForm_gt_support_scale {k : ℕ} (A : IntegerTemplate k) (i : Fin k)
    {N δ : ℝ} (hN : 1 < N) (hδ : δ ≤ 1) {n : ℕ} (hn : N ≤ n) : N ^ δ < A.primeForm i n := by
  have hpow : N ^ δ ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hN.le hδ).trans_eq (Real.rpow_one N)
  have hp : (n : ℝ) < A.primeForm i n := by exact_mod_cast primeForm_gt_variable A i n
  exact hpow.trans_lt (hn.trans_lt hp)

attribute [local irreducible] sieveDimension

theorem sieve_marked_pair_eq_one {N : ℝ} (hN : 1 < N) (A : IntegerTemplate sieveDimension)
    {d e : Fin sieveDimension → ℕ} (hd : d ∈ (sieveCoefficients N hN).support)
    (he : e ∈ (sieveCoefficients N hN).support) (i : Fin sieveDimension) {n : ℕ} (hn : N ≤ n)
    (hp : (A.primeForm i n).Prime) (hde : Nat.lcm (d i) (e i) ∣ A.primeForm i n) :
    d i = 1 ∧ e i = 1 :=
  marked_pair_eq_one sieveKernelH_pos hN hd he i hp
    (primeForm_gt_support_scale A i hN (by norm_num [sieveDelta]) hn) hde

end

end Erdos287.SinglePrimeMoment
