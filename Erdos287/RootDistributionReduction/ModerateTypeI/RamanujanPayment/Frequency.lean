import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Lattice
import Erdos287.RootDistributionReduction.ModerateTypeI.ReciprocalCentered
import Erdos287.RootDistributionReduction.RamanujanBound

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

theorem schwartz_fourier_divisible_lattice_l1 (ψ : 𝓢(ℝ, ℂ)) {M B a : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (ha : 0 < a)
    (hzero : (∫ x : ℝ, ‖ψ x‖) ≤ M * B)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B)
    (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) (d : ℕ) (hd : 0 < d) :
    (∑ h ∈ S with (d : ℤ) ∣ h, ‖𝓕 ψ (a * h)‖) ≤ 20 * B / (a * d) := by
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
  have he : (∑ n ∈ T, ‖𝓕 ψ ((a * d) * n)‖) = ∑ h ∈ A, ‖𝓕 ψ (a * h)‖ := by
    rw [sum_image hinj]
    apply sum_congr rfl
    intro h hh
    have hm : (d : ℝ) * ((h / (d : ℤ) : ℤ) : ℝ) = (h : ℝ) := by exact_mod_cast hmul h hh
    rw [mul_assoc, hm]
  rw [← he]
  exact schwartz_fourier_finite_lattice_l1 ψ hM hB (mul_pos ha (by exact_mod_cast hd)) hzero htwo T hn

theorem schwartz_fourier_gcd_lattice_l1 (ψ : 𝓢(ℝ, ℂ)) {M B a : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (ha : 0 < a)
    (hzero : (∫ x : ℝ, ‖ψ x‖) ≤ M * B)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B)
    (q : ℕ) [NeZero q] (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖𝓕 ψ (a * h)‖ * (q.gcd h.natAbs : ℝ)) ≤
      (20 * B / a) * q.divisors.card := by
  classical
  have hg (h : ℤ) : (q.gcd h.natAbs : ℝ) ≤
      ∑ d ∈ q.divisors, if d ∣ h.natAbs then (d : ℝ) else 0 := by
    have hmem : q.gcd h.natAbs ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne q⟩
    have hs := single_le_sum (f := fun d ↦ if d ∣ h.natAbs then (d : ℝ) else 0)
      (fun d hd ↦ by positivity) hmem
    simpa only [Nat.gcd_dvd_right, ite_true] using hs
  calc
    _ ≤ ∑ h ∈ S, ‖𝓕 ψ (a * h)‖ *
        ∑ d ∈ q.divisors, if d ∣ h.natAbs then (d : ℝ) else 0 :=
      sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hg h) (norm_nonneg _)
    _ = ∑ d ∈ q.divisors, (d : ℝ) * ∑ h ∈ S with (d : ℤ) ∣ h, ‖𝓕 ψ (a * h)‖ := by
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
    _ ≤ ∑ _d ∈ q.divisors, 20 * B / a := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (NeZero.pos q)
      apply (mul_le_mul_of_nonneg_left
        (schwartz_fourier_divisible_lattice_l1 ψ hM hB ha hzero htwo S hS d hd0)
        (Nat.cast_nonneg d)).trans_eq
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

def unitRamanujanSchwartzFrequency (ψ : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q] (v : ℕ) (h : ℤ) : ℂ :=
  (q : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / q) * (q.totient : ℂ)⁻¹ *
    unitRamanujanPhase q h * (if IsUnit (v : ZMod q) then 1 else 0)

theorem unitSingleSchwartzFrequency_singleton_split (ψ : 𝓢(ℝ, ℂ))
    (q c v : ℕ) [NeZero q] (hc : c.Coprime q) (h : ℤ) :
    unitSingleSchwartzFrequency ψ q c {v} (fun _ ↦ 1) h =
      (q : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / q) *
        Kloosterman.reciprocalPhase q (h * (c : ℤ)) (v : ZMod q) -
          unitRamanujanSchwartzFrequency ψ q v h := by
  rw [unitSingleSchwartzFrequency, unitSingleCompletedRoot_singleton q c v hc]
  unfold unitRamanujanSchwartzFrequency
  ring

theorem unitRamanujanPhase_norm_le (q : ℕ) [NeZero q] (h : ℤ) :
    ‖unitRamanujanPhase q h‖ ≤ (q.divisors.card : ℝ) * (q.gcd h.natAbs : ℝ) := by
  classical
  have he : unitRamanujanPhase q h = Kloosterman.sum q (h : ZMod q) 0 := by
    unfold unitRamanujanPhase Kloosterman.sum
    apply sum_congr (by ext u; simp)
    intro u hu
    simp only [zero_mul, add_zero]
  rw [he]
  exact kloosterman_zero_right_norm_le q h

theorem unitRamanujanSchwartzFrequency_l1 (ψ : 𝓢(ℝ, ℂ)) {M B : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B)
    (hzero : (∫ x : ℝ, ‖ψ x‖) ≤ M * B)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B)
    (q v : ℕ) [NeZero q] (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖unitRamanujanSchwartzFrequency ψ q v h‖) ≤
      20 * B * (q.divisors.card : ℝ) ^ 2 / q.totient := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hfactor (h : ℤ) : ‖unitRamanujanSchwartzFrequency ψ q v h‖ ≤
      (q : ℝ)⁻¹ * (q.totient : ℝ)⁻¹ * (q.divisors.card : ℝ) *
        (‖𝓕 ψ ((q : ℝ)⁻¹ * h)‖ * (q.gcd h.natAbs : ℝ)) := by
    by_cases hv : IsUnit (v : ZMod q)
    · simp only [unitRamanujanSchwartzFrequency, hv, ite_true, mul_one,
        norm_mul, norm_inv, Complex.norm_natCast]
      have hh := mul_le_mul_of_nonneg_left (unitRamanujanPhase_norm_le q h)
        (show 0 ≤ (q : ℝ)⁻¹ * ‖𝓕 ψ ((h : ℝ) / q)‖ * (q.totient : ℝ)⁻¹ by positivity)
      convert hh using 1 <;> simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    · simp only [unitRamanujanSchwartzFrequency, hv, ite_false, mul_zero, norm_zero]
      positivity
  calc
    _ ≤ ∑ h ∈ S, (q : ℝ)⁻¹ * (q.totient : ℝ)⁻¹ * (q.divisors.card : ℝ) *
        (‖𝓕 ψ ((q : ℝ)⁻¹ * h)‖ * (q.gcd h.natAbs : ℝ)) := sum_le_sum fun h hh ↦ hfactor h
    _ = ((q : ℝ)⁻¹ * (q.totient : ℝ)⁻¹ * (q.divisors.card : ℝ)) *
        ∑ h ∈ S, ‖𝓕 ψ ((q : ℝ)⁻¹ * h)‖ * (q.gcd h.natAbs : ℝ) := (mul_sum _ _ _).symm
    _ ≤ ((q : ℝ)⁻¹ * (q.totient : ℝ)⁻¹ * (q.divisors.card : ℝ)) *
        ((20 * B / (q : ℝ)⁻¹) * q.divisors.card) :=
      mul_le_mul_of_nonneg_left (schwartz_fourier_gcd_lattice_l1 ψ hM hB (inv_pos.mpr hq0)
        hzero htwo q S hS) (by positivity)
    _ = _ := by field_simp

end

end Erdos287.PairPrimeMoment
