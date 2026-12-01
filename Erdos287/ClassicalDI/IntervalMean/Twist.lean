import Erdos287.ClassicalDI.IntervalMean.Envelope

/-! Abel control of the genuine Mellin-twisted interval energy across the complete level window. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset SpectralProbe
open scoped Classical

set_option backward.isDefEq.respectTransparency false

theorem sum_Icc_eq_range {H : Type*} [AddCommMonoid H] (f : ℤ → H) (a b : ℤ) :
    (∑ n ∈ Icc a b, f n) = ∑ i ∈ range (b + 1 - a).toNat, f (a + (i : ℤ)) := by
  rw [Int.Icc_eq_finset_map, sum_map]
  rfl

theorem sum_prefix_eq_range {H : Type*} [AddCommMonoid H] (f : ℤ → H) (a : ℤ) (k : ℕ) :
    (∑ n ∈ Ico a (a + k), f n) = ∑ i ∈ range k, f (a + (i : ℤ)) := by
  rw [Int.Ico_eq_finset_map, sum_map]
  have he : (a + (k : ℤ) - a).toNat = k := by omega
  rw [he]
  rfl

theorem prefix_isInterval (a : ℤ) (k : ℕ) : IsInterval (Ico a (a + k)) := by
  refine ⟨a, a + k - 1, ?_⟩
  ext n
  simp only [mem_Ico, mem_Icc]
  omega

theorem star_spectralTwist_one (t : ℝ) {n : ℤ} (hn : 0 < n) :
    star (spectralTwist (fun _ => 1) t n) = logPhase (-t) (n : ℝ) := by
  have hnat : (n.natAbs : ℝ) = (n : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hn.le)]
  simp only [spectralTwist, one_mul, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, hnat, logPhase, unitPhase]
  congr 1
  push_cast
  ring

theorem windowSum_twist_Icc (L Y : ℝ) (hY : 0 < Y) (t : ℝ) {a b : ℤ} (ha : 0 < a) :
    windowSum L Y hY (Icc a b) (spectralTwist (fun _ => 1) t) =
      ∑ i ∈ range (b + 1 - a).toNat,
        logPhase (-t) ((a : ℝ) + i) • windowColumn L Y hY (a + (i : ℤ)) := by
  unfold windowSum
  rw [sum_Icc_eq_range]
  apply sum_congr rfl
  intro i hi
  rw [star_spectralTwist_one t (show 0 < a + (i : ℤ) by omega)]
  simp only [Int.cast_add, Int.cast_natCast]

theorem norm_windowSum_twist_le (L Y : ℝ) (hY : 0 < Y) {I : Finset ℤ} {P : ℝ}
    (hP : 0 < P) (hI : IsInterval I) (hIP : InWindow I P) (t : ℝ) :
    ‖windowSum L Y hY I (spectralTwist (fun _ => 1) t)‖ ≤
      (1 + |t| * Real.log 2) * Real.sqrt (envelope L Y hY I) := by
  obtain ⟨a, b, rfl⟩ := hI
  by_cases hab : a ≤ b
  · have haI : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab⟩
    have hbI : b ∈ Icc a b := mem_Icc.mpr ⟨hab, le_rfl⟩
    have haR : 0 < (a : ℝ) := hP.trans_le (hIP a haI).1
    have ha : 0 < a := by exact_mod_cast haR
    let n := (b + 1 - a).toNat
    have hlenInt : a + ((n - 1 : ℕ) : ℤ) = b := by dsimp only [n]; omega
    have hlen : (a : ℝ) + ((n - 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
      have hcast : (a : ℝ) + ((n - 1 : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast hlenInt
      rw [hcast]
      linarith [(hIP b hbI).2, (hIP a haI).1]
    have hpartial (k : ℕ) (hk : k ≤ n) :
        ‖∑ i ∈ range k, windowColumn L Y hY (a + (i : ℤ))‖ ≤
          Real.sqrt (envelope L Y hY (Icc a b)) := by
      have hsub : Ico a (a + k) ⊆ Icc a b := by
        intro x hx
        have hmem := mem_Ico.mp hx
        apply mem_Icc.mpr
        dsimp only [n] at hk
        omega
      rw [← sum_prefix_eq_range, ← windowSum_one]
      exact norm_windowSum_le_sqrt_envelope L Y hY hsub (prefix_isInterval a k)
    rw [windowSum_twist_Icc L Y hY t ha]
    have h := norm_sum_range_logPhase_smul_le
      (fun i => windowColumn L Y hY (a + (i : ℤ))) (-t) haR n hlen
      (Real.sqrt_nonneg _) hpartial
    simpa only [abs_neg] using h
  · have he : Icc a b = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    rw [he]
    simp only [windowSum, sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

theorem interval_twist_bound (L Y : ℝ) (hY : 0 < Y) {I : Finset ℤ} {P : ℝ}
    (hP : 0 < P) (hI : IsInterval I) (hIP : InWindow I P) (t : ℝ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Y I (spectralTwist (fun _ => 1) t) hn0 ≤
      (1 + |t| * Real.log 2) ^ 2 * intervalSup L Y P hY := by
  rw [← windowSum_norm_sq L Y hY I _ hn0]
  have hnorm := norm_windowSum_twist_le L Y hY hP hI hIP t
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt (envelope_nonneg L Y hY I)] at hsq
  have henv : envelope L Y hY I ≤ intervalSup L Y P hY := by
    apply sup'_le (subintervals_nonempty I)
      (fun J => ‖windowSum L Y hY J (fun _ => 1)‖ ^ 2)
    intro J hJ
    have hmem := mem_subintervals.mp hJ
    exact le_envelope L Y hY (hmem.1.trans (inWindow_subset hIP)) hmem.2
  exact hsq.trans (mul_le_mul_of_nonneg_left henv (sq_nonneg _))

end
end Erdos287.ClassicalDI.IntervalMean
