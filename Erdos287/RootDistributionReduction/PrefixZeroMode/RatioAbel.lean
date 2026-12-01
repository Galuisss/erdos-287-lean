import Erdos287.RootDistributionReduction.PrefixZeroMode.FiniteAbel
import Erdos287.RatioAverage.Assembly

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage

def ratioKernel (q : ℕ) (ρ : (ZMod q)ˣ) (m n : ℕ) : ℂ :=
  (if Nat.Coprime (m * n) q ∧ (m : ZMod q) = (ρ : ZMod q) * n then 1 else 0) -
    (if Nat.Coprime m q ∧ Nat.Coprime n q then (q.totient : ℂ)⁻¹ else 0)

theorem ratioError_eq_kernel (s t : Finset ℕ) (a b : ℕ → ℂ) (q : ℕ) (ρ : (ZMod q)ˣ) :
    ratioError s t a b q ρ = ∑ m ∈ s, ∑ n ∈ t, (a m * b n) * ratioKernel q ρ m n := by
  classical
  simp only [ratioError, ratioSum, coprimeMass, sum_mul_sum, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  unfold ratioKernel
  split_ifs <;> simp_all [div_eq_mul_inv]
    <;> ring

def prefixCoefficient (K : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ := if n ≤ K then a n else 0

theorem ratioError_prefix_coefficients (M k l : ℕ) (hk : k ≤ M) (hl : l ≤ M)
    (a b : ℕ → ℂ) (q : ℕ) (ρ : (ZMod q)ˣ) :
    ratioError (Icc 1 M) (Icc 1 M) (prefixCoefficient k a) (prefixCoefficient l b) q ρ =
      ratioError (Icc 1 k) (Icc 1 l) a b q ρ := by
  classical
  have hI (j : ℕ) (hj : j ≤ M) : Icc 1 j = (Icc 1 M).filter (fun n ↦ n ≤ j) := by
    ext n
    simp only [mem_filter, mem_Icc]
    omega
  rw [ratioError_eq_kernel, ratioError_eq_kernel, hI k hk, hI l hl]
  simp only [sum_filter, prefixCoefficient]
  apply sum_congr rfl
  intro m hm
  by_cases hmk : m ≤ k
  · simp only [ite_eq_left hmk]
    apply sum_congr rfl
    intro n hn
    split_ifs <;> simp
  · simp [hmk]

/-- Both smooth product windows expand into the original untwisted ratio prefixes. -/
theorem weighted_ratioError_eq_prefix_atoms (M : ℕ) (w v a b : ℕ → ℂ)
    (q : ℕ) (ρ : (ZMod q)ˣ) :
    ratioError (Icc 1 M) (Icc 1 M) (fun n ↦ w n * a n) (fun n ↦ v n * b n) q ρ =
      ∑ k ∈ Icc 1 M, ∑ l ∈ Icc 1 M, (prefixAtom w M k * prefixAtom v M l) *
        ratioError (Icc 1 M) (Icc 1 M) (prefixCoefficient k a) (prefixCoefficient l b) q ρ := by
  classical
  rw [ratioError_eq_kernel]
  have he : (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
      ((w m * a m) * (v n * b n)) * ratioKernel q ρ m n) =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
        (w m * v n) * ((a m * b n) * ratioKernel q ρ m n) := by
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    ring
  rw [he, weighted_matrix_eq_prefix_atoms M w v]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro l hl
  rw [ratioError_prefix_coefficients M k l (mem_Icc.mp hk).2 (mem_Icc.mp hl).2,
    ratioError_eq_kernel]

end

end Erdos287.PairPrimeMoment
