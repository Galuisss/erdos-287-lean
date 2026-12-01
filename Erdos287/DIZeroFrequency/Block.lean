import Erdos287.DICutoff
import Erdos287.DIZeroFrequency.IntervalGcd
import Erdos287.DIZeroFrequency.DivisorMean

namespace Erdos287.DIZeroFrequency

noncomputable section
open Finset
open scoped SchwartzMap FourierTransform

/-- The actual zero-frequency term of the `d`-Poisson expansion. -/
def zeroTerm (r : ℕ) (D C : ℝ) (u v c : ℕ+) (n : ℤ) : ℂ :=
  if (u : ℕ).Coprime ((v * c : ℕ+) : ℕ) then
    (DICutoff.phi r ((c : ℕ) / C) : ℂ) *
      ((D / ((v * c : ℕ+) : ℕ) : ℝ) : ℂ) *
      ((𝓕 (DICutoff.schwartzPhi r)) 0 *
        Kloosterman.sum ((v * c : ℕ+) : ℕ) 0
          ((n : ZMod ((v * c : ℕ+) : ℕ)) * (u : ZMod ((v * c : ℕ+) : ℕ))⁻¹))
  else 0

/-- The zero-frequency block, with every original coprimality restriction retained. -/
def zeroBlock (r : ℕ) (D C : ℝ) (U V Cs : Finset ℕ+) (Ns : Finset ℕ)
    (B : ℕ+ → ℕ+ → ℕ → ℂ) : ℂ :=
  ∑ u ∈ U, ∑ v ∈ V, ∑ n ∈ Ns, B u v n * ∑ c ∈ Cs, zeroTerm r D C u v c n

def coefficientMass (U V : Finset ℕ+) (Ns : Finset ℕ)
    (B : ℕ+ → ℕ+ → ℕ → ℂ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ V, ∑ n ∈ Ns, ‖B u v n‖ ^ 2

private theorem zeroTerm_norm_le (r : ℕ) {D : ℝ} (hD : 0 ≤ D) (C : ℝ)
    (u v c : ℕ+) (n : ℕ) :
    ‖zeroTerm r D C u v c n‖ ≤
      5 * D * (n.gcd (v : ℕ) : ℝ) / (v : ℕ) * ((n.gcd (c : ℕ) : ℝ) / (c : ℕ)) := by
  have hv : (0 : ℝ) < (v : ℕ) := by exact_mod_cast v.pos
  have hc : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
  have hvc : (0 : ℝ) < ((v * c : ℕ+) : ℕ) := by exact_mod_cast (v * c).pos
  have hphi := DICutoff.phi_bounds r ((c : ℕ) / C)
  have hK (hu : (u : ℕ).Coprime ((v * c : ℕ+) : ℕ)) :
      ‖Kloosterman.sum ((v * c : ℕ+) : ℕ) 0
        (((n : ℤ) : ZMod ((v * c : ℕ+) : ℕ)) * (u : ZMod ((v * c : ℕ+) : ℕ))⁻¹)‖ ≤
          (n.gcd (v : ℕ) : ℝ) * (n.gcd (c : ℕ) : ℝ) := by
    have hh := ramanujan_raw_inverse_bound ((v * c : ℕ+) : ℕ) n u hu
    have hg := gcd_mul_le n (v : ℕ) (c : ℕ) v.pos c.pos
    simp only [Int.natAbs_natCast, Nat.gcd_comm ((v * c : ℕ+) : ℕ) n] at hh
    exact hh.trans (by exact_mod_cast hg)
  unfold zeroTerm
  split_ifs with hu
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hphi.1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD hvc.le)]
    calc
      _ ≤ 1 * (D / ((v * c : ℕ+) : ℕ)) *
          (5 * ((n.gcd (v : ℕ) : ℝ) * (n.gcd (c : ℕ) : ℝ))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hphi.2 (div_nonneg hD hvc.le))
          (mul_le_mul (DICutoff.schwartzPhi_fourier_bound r 0) (hK hu)
            (norm_nonneg _) (by norm_num)) (by positivity) (by positivity)
      _ = _ := by
        simp only [PNat.mul_coe, Nat.cast_mul]
        field_simp
  · simp only [norm_zero]
    positivity

/-- The inner modulus sum has the explicit `50D` Ramanujan majorant. -/
theorem zeroInner_norm_le (r : ℕ) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (Cs : Finset ℕ+) (hCs : ∀ c ∈ Cs, C / 2 ≤ ((c : ℕ) : ℝ) ∧ ((c : ℕ) : ℝ) ≤ 5 * C)
    (u v : ℕ+) (n : ℕ) (hn : 0 < n) :
    ‖∑ c ∈ Cs, zeroTerm r D C u v c n‖ ≤
      50 * D * (n.gcd (v : ℕ) : ℝ) * n.divisors.card / (v : ℕ) := by
  have hnat : ∀ c ∈ Cs.image (fun c : ℕ+ ↦ (c : ℕ)),
      0 < c ∧ C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C := by
    intro c hc
    obtain ⟨c', hc', he⟩ := mem_image.mp hc
    rw [← he]
    exact ⟨c'.pos, hCs c' hc'⟩
  have hsum : (∑ c ∈ Cs, (n.gcd (c : ℕ) : ℝ) / (c : ℕ)) ≤ 10 * n.divisors.card := by
    convert sum_gcd_div_le (Cs.image (fun c : ℕ+ ↦ (c : ℕ))) hC hnat n hn using 1
    rw [sum_image]
    exact fun _ _ _ _ hh ↦ Subtype.ext hh
  calc
    _ ≤ ∑ c ∈ Cs, ‖zeroTerm r D C u v c n‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ Cs, 5 * D * (n.gcd (v : ℕ) : ℝ) / (v : ℕ) *
        ((n.gcd (c : ℕ) : ℝ) / (c : ℕ)) := sum_le_sum (fun c _ ↦ zeroTerm_norm_le r hD C u v c n)
    _ = (5 * D * (n.gcd (v : ℕ) : ℝ) / (v : ℕ)) *
        (∑ c ∈ Cs, (n.gcd (c : ℕ) : ℝ) / (c : ℕ)) := (mul_sum _ _ _).symm
    _ ≤ (5 * D * (n.gcd (v : ℕ) : ℝ) / (v : ℕ)) * (10 * n.divisors.card) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem card_pnat_le (S : Finset ℕ+) {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ u ∈ S, ((u : ℕ) : ℝ) ≤ T) : (S.card : ℝ) ≤ T := by
  have hh := card_multiples_le (S.image (fun u : ℕ+ ↦ (u : ℕ))) 1 (by decide) hT
    (fun u hu ↦ by
      obtain ⟨v, hv, he⟩ := mem_image.mp hu
      rw [← he]
      exact ⟨v.pos, hS v hv⟩)
  have hcard : (S.image (fun u : ℕ+ ↦ (u : ℕ))).card = S.card :=
    card_image_iff.mpr (fun _ _ _ _ h ↦ Subtype.ext h)
  simpa only [one_dvd, filter_true, hcard, Nat.cast_one, div_one] using hh

private theorem pnat_dyadic_mean (Vs : Finset ℕ+) {V W : ℝ} (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hVs : ∀ v ∈ Vs, V ≤ ((v : ℕ) : ℝ) ∧ ((v : ℕ) : ℝ) ≤ 2 * V) :
    (∑ v ∈ Vs, ∑ n ∈ Ioc 0 ⌊2 * W⌋₊,
      ((n.gcd (v : ℕ) : ℝ) * n.divisors.card / (v : ℕ)) ^ 2) ≤
        8 * W * (1 + Real.log (2 * W)) ^ 3 * (1 + Real.log (2 * V)) ^ 3 := by
  have hnat : ∀ v ∈ Vs.image (fun v : ℕ+ ↦ (v : ℕ)),
      V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V := by
    intro v hv
    obtain ⟨v', hv', he⟩ := mem_image.mp hv
    rw [← he]
    exact hVs v' hv'
  have hh := dyadic_gcd_divisor_mean (Vs.image (fun v : ℕ+ ↦ (v : ℕ))) hV hW hnat
  rw [sum_image (g := fun v : ℕ+ ↦ (v : ℕ))
    (fun _ _ _ _ h ↦ Subtype.ext h)] at hh
  simpa only [div_pow, mul_pow] using hh

/-- The corrected DI zero-frequency estimate for the actual complete Kloosterman block. -/
theorem zeroBlock_norm_sq_le (r : ℕ) {D C U V W : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (Us Vs Cs : Finset ℕ+)
    (hUs : ∀ u ∈ Us, U < ((u : ℕ) : ℝ) ∧ ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, V < ((v : ℕ) : ℝ) ∧ ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, C / 2 ≤ ((c : ℕ) : ℝ) ∧ ((c : ℕ) : ℝ) ≤ 5 * C)
    (B : ℕ+ → ℕ+ → ℕ → ℂ) :
    ‖zeroBlock r D C Us Vs Cs (Ioc 0 ⌊2 * W⌋₊) B‖ ^ 2 ≤
      40000 * D ^ 2 * U * W * (1 + Real.log (2 * V)) ^ 3 *
        (1 + Real.log (2 * W)) ^ 3 * coefficientMass Us Vs (Ioc 0 ⌊2 * W⌋₊) B := by
  let Ns := Ioc 0 ⌊2 * W⌋₊
  let J := Us ×ˢ (Vs ×ˢ Ns)
  let A : ℕ+ × (ℕ+ × ℕ) → ℝ := fun p ↦ ‖B p.1 p.2.1 p.2.2‖
  let T : ℕ+ × (ℕ+ × ℕ) → ℝ := fun p ↦
    (p.2.2.gcd (p.2.1 : ℕ) : ℝ) * p.2.2.divisors.card / (p.2.1 : ℕ)
  have hT : ∀ p, 0 ≤ T p := fun p ↦ by dsimp [T]; positivity
  have hmass : (∑ p ∈ J, A p ^ 2) = coefficientMass Us Vs Ns B := by
    simp only [J, A, sum_product, coefficientMass]
  have hcard : (Us.card : ℝ) ≤ 2 * U := card_pnat_le Us (by linarith) (fun u hu ↦ (hUs u hu).2)
  have hmean : (∑ p ∈ J, T p ^ 2) ≤
      16 * U * W * (1 + Real.log (2 * W)) ^ 3 * (1 + Real.log (2 * V)) ^ 3 := by
    calc
      _ = (Us.card : ℝ) * (∑ v ∈ Vs, ∑ n ∈ Ns,
          ((n.gcd (v : ℕ) : ℝ) * n.divisors.card / (v : ℕ)) ^ 2) := by
        simp only [J, T, sum_product, sum_const, nsmul_eq_mul]
      _ ≤ (2 * U) *
          (8 * W * (1 + Real.log (2 * W)) ^ 3 * (1 + Real.log (2 * V)) ^ 3) :=
        mul_le_mul hcard (pnat_dyadic_mean Vs hV hW (fun v hv ↦ ⟨(hVs v hv).1.le, (hVs v hv).2⟩))
          (sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _))) (by linarith)
      _ = _ := by ring
  have hnorm : ‖zeroBlock r D C Us Vs Cs Ns B‖ ≤ 50 * D * ∑ p ∈ J, A p * T p := by
    simp only [zeroBlock, J, A, T, sum_product, mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro u hu
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro v hv
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n hn
    rw [← mul_sum, norm_mul]
    calc
      _ ≤ ‖B u v n‖ * (50 * D * (n.gcd (v : ℕ) : ℝ) * n.divisors.card / (v : ℕ)) :=
        mul_le_mul_of_nonneg_left
          (zeroInner_norm_le r hD hC Cs hCs u v n (mem_Ioc.mp hn).1) (norm_nonneg _)
      _ = _ := by ring
  have hcauchy := sum_mul_sq_le_sq_mul_sq J A T
  have hnormsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hsq : ‖zeroBlock r D C Us Vs Cs Ns B‖ ^ 2 ≤
      (50 * D) ^ 2 * ((∑ p ∈ J, A p ^ 2) * (∑ p ∈ J, T p ^ 2)) := by
    rw [mul_pow] at hnormsq
    exact hnormsq.trans (mul_le_mul_of_nonneg_left hcauchy (sq_nonneg _))
  rw [hmass] at hsq
  calc
    _ ≤ (50 * D) ^ 2 * (coefficientMass Us Vs Ns B *
        (16 * U * W * (1 + Real.log (2 * W)) ^ 3 * (1 + Real.log (2 * V)) ^ 3)) :=
      hsq.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmean (by
          unfold coefficientMass
          exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _))
        (sq_nonneg _))
    _ = _ := by ring

end

end Erdos287.DIZeroFrequency
