import Erdos287.KuznetsovRadial.SameSignNeumannArithmetic
import Erdos287.HolomorphicPoincare.MixedGaussianModuli

/-! Actual joint odd-order and mixed-modulus absolute convergence for the discrete J projection. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter BesselTransform MaassPoincare HolomorphicPoincare KuznetsovRadial
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem norm_mixedKloostermanSum_le_seed {u v : ℕ} (q : MixedModulus u v) (n m : ℕ) (hm : 0 < m) :
    ‖mixedKloostermanSum q m n‖ ≤ ((v * q.val).divisors.card : ℝ) * Real.sqrt m * Real.sqrt (v * q.val : ℕ) := by
  rw [mixedKloostermanSum, kloostermanSum_eq_project, Kloosterman.sum_intCast]
  have hh := Kloosterman.completeKloosterman_weil_zmod (v * q.val) (n : ZMod (v * q.val)) (mixedReciprocalFrequency m q)
  have hd : Nat.gcd (v * q.val) ((n : ZMod (v * q.val)).val.gcd (mixedReciprocalFrequency m q).natAbs) ∣
      Nat.gcd (v * q.val) (mixedReciprocalFrequency m q).natAbs :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  rw [mixedReciprocalFrequency_gcd] at hd
  have hg := Nat.le_of_dvd hm (hd.trans (Nat.gcd_dvd_right _ _))
  have hgR : ((Nat.gcd (v * q.val) ((n : ZMod (v * q.val)).val.gcd (mixedReciprocalFrequency m q).natAbs)) : ℝ) ≤ m := by
    exact_mod_cast hg
  simpa only [mixedReciprocalFrequency, Int.cast_natCast] using hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgR) (by positivity)) (by positivity))

def mixedNeumannArithmeticTerm {u v : ℕ} {Y : ℝ} (g : LogTest Y) (n m : ℕ)
    (k : ℕ) (q : MixedModulus u v) : ℂ :=
  mixedKloostermanSum q m n / (mixedRealModulus q : ℂ) * neumannTerm g (2 * k + 1)
    ((((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ))

lemma norm_mixedNeumannArithmeticTerm_le {u v : ℕ} (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (n m : ℕ) (hm : 0 < m) (k : ℕ) (q : MixedModulus u v) :
    ‖mixedNeumannArithmeticTerm g n m k q‖ ≤
      neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * ((v * q.val).divisors.card : ℝ) * (v * q.val : ℕ) ^ (-1 - (1 / 2 : ℝ))) := by
  have hq : (0 : ℝ) < (v * q.val : ℕ) := by exact_mod_cast q.property.1
  have hc := mixedRealModulus_one_le hu q
  have hc0 : 0 < mixedRealModulus q := lt_of_lt_of_le zero_lt_one hc
  have hRq := mixedRealModulus_ge_arithmetic hu q
  have hR : 0 ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by positivity
  have hz : ‖(((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ)‖ ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, le_refl]
  have hJ := (norm_neumannTerm_div_le g hR hc (by omega : 1 ≤ 2 * k + 1) hz).trans
    (div_le_div_of_nonneg_left (neumannMajorant_nonneg g hR _) hq hRq)
  have hK := (div_le_div_of_nonneg_right (norm_mixedKloostermanSum_le_seed q n m hm) hc0.le).trans
    (div_le_div_of_nonneg_left (by positivity) hq hRq)
  rw [mixedNeumannArithmeticTerm, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  apply (mul_le_mul hK hJ (norm_nonneg _) (by positivity)).trans_eq
  have he : Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2 =
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * ((v * q.val).divisors.card : ℝ) * (Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

theorem summable_norm_mixedNeumannArithmeticTerm {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {Y : ℝ} (g : LogTest Y) (n m : ℕ) (hm : 0 < m) :
    Summable (fun p : ℕ × MixedModulus u v => ‖mixedNeumannArithmeticTerm g n m p.1 p.2‖) := by
  have hinj : Function.Injective (fun q : MixedModulus u v => v * q.val) := by
    intro q r h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hv h)
  have hs := ((SinglePrimeMoment.divisor_rpow_summable (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective hinj).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : MixedModulus u v => (Real.sqrt m) * ((v * q.val).divisors.card : ℝ) *
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    dsimp only [Function.comp_apply]
    ring
  have hmajor := (summable_neumannMajorant_odd g (4 * Real.pi * Real.sqrt ((n : ℝ) * m))).mul_of_nonneg hs'
    (fun k => neumannMajorant_nonneg g (by positivity) _) (fun q => by positivity)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_mixedNeumannArithmeticTerm_le hu g n m hm p.1 p.2) hmajor

end
end Erdos287.DoubleHeight
