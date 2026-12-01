import Erdos287.RootDistributionReduction.RamanujanBound
import Erdos287.RootDistributionReduction.CutoffLatticeSum

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem cutoffFourier_divisible_lattice_l1 (r : ℕ) (hr : 1 ≤ r) {a : ℝ} (ha : 0 < a)
    (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) (d : ℕ) (hd : 0 < d) :
    (∑ h ∈ S with (d : ℤ) ∣ h, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖) ≤
      100 * (16 * (r + 1 : ℝ)) / (a * d) := by
  classical
  let A := S.filter (fun h ↦ (d : ℤ) ∣ h)
  let T := A.image (fun h ↦ h / (d : ℤ))
  have hmul (h : ℤ) (hh : h ∈ A) : (d : ℤ) * (h / (d : ℤ)) = h :=
    Int.mul_ediv_cancel_of_dvd (mem_filter.mp hh).2
  have hinj : Set.InjOn (fun h : ℤ ↦ h / (d : ℤ)) (↑A : Set ℤ) := by
    intro h hh k hk he
    change h / (d : ℤ) = k / (d : ℤ) at he
    calc
      h = (d : ℤ) * (h / (d : ℤ)) := (hmul h hh).symm
      _ = (d : ℤ) * (k / (d : ℤ)) := congrArg ((d : ℤ) * ·) he
      _ = k := hmul k hk
  have hn : ∀ n ∈ T, n ≠ 0 := by
    intro n hn he
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
    apply hS h (mem_filter.mp hh).1
    rw [← hmul h hh, he, mul_zero]
  have he : (∑ n ∈ T, ‖𝓕 (DICutoff.schwartzPhi r) ((a * d) * n)‖) =
      ∑ h ∈ A, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖ := by
    rw [sum_image hinj]
    apply sum_congr rfl
    intro h hh
    have hm : (d : ℝ) * ((h / (d : ℤ) : ℤ) : ℝ) = (h : ℝ) := by
      exact_mod_cast hmul h hh
    rw [mul_assoc, hm]
  rw [← he]
  exact cutoffFourier_finite_lattice_l1 r hr (mul_pos ha (by exact_mod_cast hd)) T hn

theorem cutoffFourier_gcd_lattice_l1 (r : ℕ) (hr : 1 ≤ r) {a : ℝ} (ha : 0 < a)
    (q : ℕ) [NeZero q] (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖ * (q.gcd h.natAbs : ℝ)) ≤
      (100 * (16 * (r + 1 : ℝ)) / a) * q.divisors.card := by
  classical
  have hg (h : ℤ) : (q.gcd h.natAbs : ℝ) ≤
      ∑ d ∈ q.divisors, if d ∣ h.natAbs then (d : ℝ) else 0 := by
    have hmem : q.gcd h.natAbs ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne q⟩
    have hs := single_le_sum (f := fun d ↦ if d ∣ h.natAbs then (d : ℝ) else 0)
      (fun d hd ↦ by positivity) hmem
    simpa only [Nat.gcd_dvd_right, ite_true] using hs
  calc
    _ ≤ ∑ h ∈ S, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖ *
        ∑ d ∈ q.divisors, if d ∣ h.natAbs then (d : ℝ) else 0 := by
      exact sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hg h) (norm_nonneg _)
    _ = ∑ d ∈ q.divisors, (d : ℝ) *
        ∑ h ∈ S with (d : ℤ) ∣ h, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖ := by
      simp only [mul_sum, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro h hh
      by_cases hp : d ∣ h.natAbs
      · have hp' : (d : ℤ) ∣ h := Int.natCast_dvd.mpr hp
        simp only [hp, hp', ite_true]
        ring
      · have hp' : ¬(d : ℤ) ∣ h := fun hh ↦ hp (Int.natCast_dvd.mp hh)
        simp only [hp, hp', ite_false, mul_zero, zero_mul]
    _ ≤ ∑ _d ∈ q.divisors, 100 * (16 * (r + 1 : ℝ)) / a := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (NeZero.pos q)
      apply (mul_le_mul_of_nonneg_left
        (cutoffFourier_divisible_lattice_l1 r hr ha S hS d hd0) (Nat.cast_nonneg d)).trans_eq
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The b=0 sector of the original Poisson weight is paid by a finite
divisor bound, uniformly in the original positive mesh. -/
theorem ramanujan_cutoff_frequency_bound (r : ℕ) (hr : 1 ≤ r) {a : ℝ} (ha : 0 < a)
    (q : ℕ) [NeZero q] (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖(a : ℂ) * 𝓕 (DICutoff.schwartzPhi r) (a * h) *
      Kloosterman.sum q (h : ZMod q) 0‖) ≤
      (100 * (16 * (r + 1 : ℝ))) * (q.divisors.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ h ∈ S, a * (q.divisors.card : ℝ) *
        (‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖ * (q.gcd h.natAbs : ℝ)) := by
      apply sum_le_sum
      intro h hh
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left (kloosterman_zero_right_norm_le q h)
        (by positivity : 0 ≤ a * ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖)).trans_eq (by ring)
    _ = a * (q.divisors.card : ℝ) *
        ∑ h ∈ S, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖ * (q.gcd h.natAbs : ℝ) :=
      (mul_sum _ _ _).symm
    _ ≤ a * (q.divisors.card : ℝ) *
        ((100 * (16 * (r + 1 : ℝ)) / a) * q.divisors.card) :=
      mul_le_mul_of_nonneg_left (cutoffFourier_gcd_lattice_l1 r hr ha q S hS) (by positivity)
    _ = _ := by field_simp


attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem ramanujan_cutoff_frequency_bound_M26 {N a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (ha : 0 < a)
    (q : ℕ) [NeZero q] (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖(a : ℂ) * 𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * h) *
      Kloosterman.sum q (h : ZMod q) 0‖) ≤
      N ^ DITail.omega * (q.divisors.card : ℝ) ^ 2 := by
  apply (ramanujan_cutoff_frequency_bound DICutoff.order (by
    unfold DICutoff.order
    norm_num) ha q S hS).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (show 100 * (16 * (DICutoff.order + 1 : ℝ)) ≤ (10 : ℝ) ^ 200 by
    norm_num [DICutoff.order]).trans (fixed_large_log_derivative_constant_M26 hN)

end

end Erdos287.PairPrimeMoment
