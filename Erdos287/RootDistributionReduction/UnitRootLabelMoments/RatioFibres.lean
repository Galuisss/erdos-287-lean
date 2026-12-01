import Erdos287.ProgressionDivisors.GcdMean
import Erdos287.DIZeroFrequency.DivisorMean

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

/-- A gcd fibre forces an exact multiple in its moving arithmetic label. -/
theorem ratioGcdFibre_quotient_dvd {A B g r : ℕ} (hg : 0 < g)
    (hfibre : Nat.gcd (A * r) B = g) : g / Nat.gcd A g ∣ r := by
  have hc : 0 < Nat.gcd A g := Nat.gcd_pos_of_pos_right A hg
  have hmul : g ∣ A * r := hfibre ▸ Nat.gcd_dvd_left (A * r) B
  have hgr : g ∣ Nat.gcd A g * r := by
    have hh : g ∣ Nat.gcd (g * r) (A * r) :=
      Nat.dvd_gcd (dvd_mul_right _ _) hmul
    simpa only [Nat.gcd_mul_right, Nat.gcd_comm g A] using hh
  apply Nat.dvd_of_mul_dvd_mul_left hc
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_right A g)] using hgr

theorem ratioGcdFibre_fixed_gcd_dvd {A B g : ℕ} (hgB : g ∣ B) :
    Nat.gcd A g ∣ Nat.gcd A B :=
  Nat.dvd_gcd (Nat.gcd_dvd_left A g) ((Nat.gcd_dvd_right A g).trans hgB)

/-- Divisor weights on positive multiples retain their exact reciprocal density. -/
theorem divisor_harmonic_multiples_le (J R d : ℕ) (hd : 0 < d) :
    (∑ r ∈ Icc 1 R with d ∣ r, (r.divisors.card : ℝ) ^ J / r) ≤
      ((d.divisors.card : ℝ) ^ J / d) *
        ∑ t ∈ Icc 1 (R / d), (t.divisors.card : ℝ) ^ J / t := by
  classical
  have hI (X : ℕ) : Icc 1 X = Ioc 0 X := by
    ext r
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hI R, DIZeroFrequency.sum_multiples_eq R d hd, hI (R / d), mul_sum]
  apply sum_le_sum
  intro t ht
  rw [div_mul_div_comm, Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact_mod_cast ProgressionDivisors.card_divisors_mul_le d t

/-- Exact gcd-fibre harmonic gain, before any logarithmic estimate. -/
theorem ratioGcdFibre_divisor_harmonic_le (A B g R J : ℕ) (hg : 0 < g) :
    (∑ r ∈ Icc 1 R with Nat.gcd (A * r) B = g,
      (r.divisors.card : ℝ) ^ J / r) ≤
      ((Nat.gcd A g : ℝ) / g) * ((g / Nat.gcd A g).divisors.card : ℝ) ^ J *
        ∑ t ∈ Icc 1 (R / (g / Nat.gcd A g)), (t.divisors.card : ℝ) ^ J / t := by
  classical
  let c := Nat.gcd A g
  let d := g / c
  have hc : 0 < c := Nat.gcd_pos_of_pos_right A hg
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_right A g)) hc
  have hcd : c * d = g := Nat.mul_div_cancel' (Nat.gcd_dvd_right A g)
  have hsub : (Icc 1 R).filter (fun r ↦ Nat.gcd (A * r) B = g) ⊆
      (Icc 1 R).filter (fun r ↦ d ∣ r) := by
    intro r hr
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,
      ratioGcdFibre_quotient_dvd hg (mem_filter.mp hr).2⟩
  have hinv : (d : ℝ)⁻¹ = (c : ℝ) / g := by
    have he : (g : ℝ) = (c : ℝ) * d := by exact_mod_cast hcd.symm
    rw [he]
    field_simp
  have hcoeff : (d.divisors.card : ℝ) ^ J / d =
      ((c : ℝ) / g) * (d.divisors.card : ℝ) ^ J := by
    rw [div_eq_mul_inv, hinv]
    ring
  calc
    _ ≤ ∑ r ∈ Icc 1 R with d ∣ r, (r.divisors.card : ℝ) ^ J / r :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ _ := by simpa only [hcoeff] using divisor_harmonic_multiples_le J R d hd

/-- The exact bound also applies to arbitrary literal subfamilies. -/
theorem ratioGcdFibre_divisor_harmonic_subfamily_le
    (A B g R J : ℕ) (hg : 0 < g) (S : Finset ℕ)
    (hS : S ⊆ (Icc 1 R).filter (fun r ↦ Nat.gcd (A * r) B = g)) :
    (∑ r ∈ S, (r.divisors.card : ℝ) ^ J / r) ≤
      ((Nat.gcd A g : ℝ) / g) * ((g / Nat.gcd A g).divisors.card : ℝ) ^ J *
        ∑ t ∈ Icc 1 (R / (g / Nat.gcd A g)), (t.divisors.card : ℝ) ^ J / t :=
  (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)).trans
    (ratioGcdFibre_divisor_harmonic_le A B g R J hg)

/-- The lcm denominator exposes the gcd of the genuine fibre. -/
theorem ratioGcdFibre_div_lcm_eq (A B g r : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hfibre : Nat.gcd (A * r) B = g) (x : ℝ) :
    x / (Nat.lcm (A * r) B : ℝ) = ((g : ℝ) / ((A : ℝ) * B)) * (x / r) := by
  have hL : 0 < Nat.lcm (A * r) B := Nat.lcm_pos (Nat.mul_pos hA hr) hB
  have he : (g : ℝ) * (Nat.lcm (A * r) B : ℝ) = (A : ℝ) * r * B := by
    exact_mod_cast (hfibre ▸ Nat.gcd_mul_lcm (A * r) B)
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hL' : (0 : ℝ) < Nat.lcm (A * r) B := by exact_mod_cast hL
  field_simp
  nlinarith only [congrArg (fun z : ℝ ↦ x * z) he]

/-- The forced-multiple gain cancels the fibre gcd in the true lcm weight. -/
theorem ratioGcdFibre_divisor_lcm_le (A B g R J : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) :
    (∑ r ∈ Icc 1 R with Nat.gcd (A * r) B = g,
      (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)) ≤
      ((Nat.gcd A g : ℝ) / ((A : ℝ) * B)) * ((g / Nat.gcd A g).divisors.card : ℝ) ^ J *
        ∑ t ∈ Icc 1 (R / (g / Nat.gcd A g)), (t.divisors.card : ℝ) ^ J / t := by
  classical
  calc
    _ = ((g : ℝ) / ((A : ℝ) * B)) *
        ∑ r ∈ Icc 1 R with Nat.gcd (A * r) B = g, (r.divisors.card : ℝ) ^ J / r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      exact ratioGcdFibre_div_lcm_eq A B g r hA hB
        (mem_Icc.mp (mem_filter.mp hr).1).1 (mem_filter.mp hr).2 _
    _ ≤ ((g : ℝ) / ((A : ℝ) * B)) *
        (((Nat.gcd A g : ℝ) / g) * ((g / Nat.gcd A g).divisors.card : ℝ) ^ J *
          ∑ t ∈ Icc 1 (R / (g / Nat.gcd A g)), (t.divisors.card : ℝ) ^ J / t) :=
      mul_le_mul_of_nonneg_left (ratioGcdFibre_divisor_harmonic_le A B g R J hg) (by positivity)
    _ = _ := by
      have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      field_simp

/-- Explicit divisor harmonic means, with symbolic order and logarithmic degree. -/
theorem ratioDivisorHarmonic_nat_le (R J : ℕ) :
    (∑ t ∈ Icc 1 R, (t.divisors.card : ℝ) ^ J / t) ≤
      (1 + Real.log R) ^ (2 ^ J) := by
  by_cases hR : R = 0
  · subst R
    simp
  · simpa only [Nat.floor_natCast] using
      ProgressionDivisors.sum_divisor_pow_div_le_real J
        (show (1 : ℝ) ≤ R by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR)

theorem ratioGcdFibre_divisor_harmonic_polylog_le (A B g R J : ℕ) (hg : 0 < g) :
    (∑ r ∈ Icc 1 R with Nat.gcd (A * r) B = g,
      (r.divisors.card : ℝ) ^ J / r) ≤
      ((Nat.gcd A g : ℝ) / g) * ((g / Nat.gcd A g).divisors.card : ℝ) ^ J *
        (1 + Real.log (R / (g / Nat.gcd A g) : ℕ)) ^ (2 ^ J) :=
  (ratioGcdFibre_divisor_harmonic_le A B g R J hg).trans
    (mul_le_mul_of_nonneg_left (ratioDivisorHarmonic_nat_le _ J) (by positivity))

theorem ratioGcdFibre_divisor_lcm_polylog_le (A B g R J : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) :
    (∑ r ∈ Icc 1 R with Nat.gcd (A * r) B = g,
      (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)) ≤
      ((Nat.gcd A g : ℝ) / ((A : ℝ) * B)) * ((g / Nat.gcd A g).divisors.card : ℝ) ^ J *
        (1 + Real.log (R / (g / Nat.gcd A g) : ℕ)) ^ (2 ^ J) :=
  (ratioGcdFibre_divisor_lcm_le A B g R J hA hB hg).trans
    (mul_le_mul_of_nonneg_left (ratioDivisorHarmonic_nat_le _ J) (by positivity))

/-- A genuine divisor fibre has a bound independent of its gcd value. -/
theorem ratioGcdFibre_divisor_lcm_uniform_le (A B g R J : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (hgB : g ∣ B) :
    (∑ r ∈ Icc 1 R with Nat.gcd (A * r) B = g,
      (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
        (1 + Real.log R) ^ (2 ^ J) := by
  have hC : ((Nat.gcd A g : ℝ) / ((A : ℝ) * B)) ≤
      (Nat.gcd A B : ℝ) / ((A : ℝ) * B) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left B hA)
      (ratioGcdFibre_fixed_gcd_dvd hgB)
  have hdB : g / Nat.gcd A g ∣ B :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right A g)).trans hgB
  have hτ : ((g / Nat.gcd A g).divisors.card : ℝ) ^ J ≤ (B.divisors.card : ℝ) ^ J := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast ProgressionDivisors.divisor_card_le_of_dvd hB.ne' hdB
  have hH : (∑ t ∈ Icc 1 (R / (g / Nat.gcd A g)), (t.divisors.card : ℝ) ^ J / t) ≤
      (1 + Real.log R) ^ (2 ^ J) := by
    apply (sum_le_sum_of_subset_of_nonneg (show Icc 1 (R / (g / Nat.gcd A g)) ⊆ Icc 1 R from
      fun t ht ↦ mem_Icc.mpr ⟨(mem_Icc.mp ht).1,
        (mem_Icc.mp ht).2.trans (Nat.div_le_self _ _)⟩) (by intros; positivity)).trans
    exact ratioDivisorHarmonic_nat_le R J
  apply (ratioGcdFibre_divisor_lcm_le A B g R J hA hB hg).trans
  exact mul_le_mul (mul_le_mul hC hτ (by positivity) (by positivity)) hH
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity)

theorem ratioGcdFibre_divisor_lcm_uniform_subfamily_le
    (A B g R J : ℕ) (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (hgB : g ∣ B)
    (S : Finset ℕ) (hS : S ⊆ (Icc 1 R).filter (fun r ↦ Nat.gcd (A * r) B = g)) :
    (∑ r ∈ S, (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
        (1 + Real.log R) ^ (2 ^ J) :=
  (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)).trans
    (ratioGcdFibre_divisor_lcm_uniform_le A B g R J hA hB hg hgB)

/-- The common base in the two actual prime moduli is retained exactly. -/
theorem ratioGcdFibre_common_scale_cost (base aux₁ aux₂ r₂ : ℕ) (hbase : 0 < base) :
    ((Nat.gcd (base * aux₁) (base * aux₂ * r₂) : ℝ) /
      (((base * aux₁ : ℕ) : ℝ) * (base * aux₂ * r₂ : ℕ))) =
      (Nat.gcd aux₁ (aux₂ * r₂) : ℝ) / ((base : ℝ) * aux₁ * aux₂ * r₂) := by
  have hgc : Nat.gcd (base * aux₁) (base * aux₂ * r₂) = base * Nat.gcd aux₁ (aux₂ * r₂) := by
    rw [mul_assoc, Nat.gcd_mul_left]
  have hb : (base : ℝ) ≠ 0 := by exact_mod_cast hbase.ne'
  rw [hgc]
  push_cast
  field_simp

theorem ratioGcdFibre_common_scale_uniform_le (base aux₁ aux₂ r₂ g R J : ℕ)
    (hbase : 0 < base) (haux₁ : 0 < aux₁) (haux₂ : 0 < aux₂) (hr₂ : 0 < r₂)
    (hg : 0 < g) (hgB : g ∣ base * aux₂ * r₂) :
    (∑ r₁ ∈ Icc 1 R with Nat.gcd (base * aux₁ * r₁) (base * aux₂ * r₂) = g,
      (r₁.divisors.card : ℝ) ^ J / (Nat.lcm (base * aux₁ * r₁) (base * aux₂ * r₂) : ℝ)) ≤
      ((Nat.gcd aux₁ (aux₂ * r₂) : ℝ) / ((base : ℝ) * aux₁ * aux₂ * r₂)) *
        ((base * aux₂ * r₂).divisors.card : ℝ) ^ J * (1 + Real.log R) ^ (2 ^ J) := by
  simpa only [ratioGcdFibre_common_scale_cost base aux₁ aux₂ r₂ hbase] using
    ratioGcdFibre_divisor_lcm_uniform_le (base * aux₁) (base * aux₂ * r₂) g R J
      (Nat.mul_pos hbase haux₁) (Nat.mul_pos (Nat.mul_pos hbase haux₂) hr₂) hg hgB

end

end Erdos287.PairPrimeMoment
