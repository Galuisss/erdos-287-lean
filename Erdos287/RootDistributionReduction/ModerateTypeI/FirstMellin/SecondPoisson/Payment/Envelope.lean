module

public import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Payment.Powers
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

def typeISecondPaymentNaturalGain (P₀ P : ℝ) : ℝ := min 1 ((P₀ / P) ^ 2)

theorem typeISecondPayment_natural_mass {P₀ P : ℝ} (hP₀ : 0 < P₀) (hP : 0 < P) :
    P * typeISecondPaymentNaturalGain P₀ P ^ 2 ≤ P₀ := by
  have hg0 : 0 ≤ typeISecondPaymentNaturalGain P₀ P := by unfold typeISecondPaymentNaturalGain; positivity
  by_cases hh : P ≤ P₀
  · have hg : typeISecondPaymentNaturalGain P₀ P ≤ 1 := min_le_left _ _
    have hs : typeISecondPaymentNaturalGain P₀ P ^ 2 ≤ 1 := by nlinarith only [hg0, hg]
    exact ((mul_le_mul_of_nonneg_left hs hP.le).trans_eq (mul_one P)).trans hh
  have hr : P₀ / P ≤ 1 := (div_le_one hP).mpr (le_of_not_ge hh)
  have hr0 : 0 ≤ P₀ / P := div_nonneg hP₀.le hP.le
  have hs : (P₀ / P) ^ 2 ≤ 1 := pow_le_one₀ hr0 hr
  unfold typeISecondPaymentNaturalGain
  rw [min_eq_right hs]
  calc
    _ = P₀ * (P₀ / P) ^ 3 := by field_simp <;> ring
    _ ≤ P₀ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr) hP₀.le
    _ = _ := mul_one _

theorem typeISecondPayment_natural_sqrt {P₀ P : ℝ} (hP₀ : 0 < P₀) (hP : 0 < P) :
    Real.sqrt P * typeISecondPaymentNaturalGain P₀ P ≤ Real.sqrt P₀ := by
  apply (sq_le_sq₀ (by unfold typeISecondPaymentNaturalGain; positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hP₀.le]
  exact typeISecondPayment_natural_mass hP₀ hP

theorem typeISecondPayment_small_class_weight {ν H F Q : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hν : ν ≤ H / (F * Q)) :
    ν ^ 2 ≤ H / (F * Q) := by
  have hh : ν ^ 2 ≤ ν := by nlinarith only [hν0, hν1]
  exact hh.trans hν

theorem typeISecondPayment_density_power {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (hj : j ≤ 7) :
    a ^ j / (1 + a) ^ 7 ≤ 1 := by
  apply (div_le_one (by positivity : 0 < (1 + a) ^ 7)).mpr
  exact (pow_le_pow_left₀ ha (by linarith : a ≤ 1 + a) j).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + a) hj)

theorem typeISecondPayment_small_moment {k R H F Q ν : ℝ}
    (hk : 0 ≤ k) (hH : 0 ≤ H) (hF : 0 < F) (hQ : 0 < Q)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hν : ν ≤ H / (F * Q)) :
    (2 * k * R ^ 2 * H / F) * ν ^ 2 ≤ 2 * k * R ^ 2 * H ^ 2 / (F ^ 2 * Q) := by
  calc
    _ ≤ (2 * k * R ^ 2 * H / F) * (H / (F * Q)) :=
      mul_le_mul_of_nonneg_left (typeISecondPayment_small_class_weight hν0 hν1 hν) (by positivity)
    _ = _ := by field_simp <;> ring

theorem typeISecondPayment_two_moments {k₆ k₇ R H F Q ν : ℝ}
    (hk₆ : 0 ≤ k₆) (hkk : k₆ ≤ k₇) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hF : 0 < F) (hQ : 0 < Q) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hν : ν ≤ H / (F * Q)) :
    2 * ν ^ 2 * (2 * k₆ * R ^ 2 * H / F) +
      2 * (4 * k₆ * R ^ 2 * H ^ 2 / (F ^ 2 * Q) + 4 * k₇ * R * H ^ 3 / F) ≤
        16 * k₇ * (R ^ 2 * H ^ 2 / (F ^ 2 * Q) + R * H ^ 3 / F) := by
  have hs := typeISecondPayment_small_moment (R := R) hk₆ hH hF hQ hν0 hν1 hν
  have h₁ := mul_le_mul_of_nonneg_right hkk (by positivity : 0 ≤ R ^ 2 * H ^ 2 / (F ^ 2 * Q))
  have h₂ : 0 ≤ k₇ * (R * H ^ 3 / F) := mul_nonneg (hk₆.trans hkk) (by positivity)
  have h₃ : 0 ≤ k₇ * (R ^ 2 * H ^ 2 / (F ^ 2 * Q)) := mul_nonneg (hk₆.trans hkk) (by positivity)
  calc
    _ = 2 * ((2 * k₆ * R ^ 2 * H / F) * ν ^ 2) +
        8 * (k₆ * (R ^ 2 * H ^ 2 / (F ^ 2 * Q))) + 8 * (k₇ * (R * H ^ 3 / F)) := by ring
    _ ≤ 2 * (2 * k₆ * R ^ 2 * H ^ 2 / (F ^ 2 * Q)) +
        8 * (k₆ * (R ^ 2 * H ^ 2 / (F ^ 2 * Q))) + 8 * (k₇ * (R * H ^ 3 / F)) := by gcongr
    _ = 12 * (k₆ * (R ^ 2 * H ^ 2 / (F ^ 2 * Q))) + 8 * (k₇ * (R * H ^ 3 / F)) := by ring
    _ ≤ 12 * (k₇ * (R ^ 2 * H ^ 2 / (F ^ 2 * Q))) + 8 * (k₇ * (R * H ^ 3 / F)) := by gcongr
    _ ≤ _ := by nlinarith only [h₂, h₃]

def typeISecondPaymentPhysicalPacket (d F J Q R S x M H a : ℝ) : ℝ :=
  (J ^ 2 * F ^ 4 * Q ^ 7 * M / (d ^ 3 * S * x)) *
    (R ^ 2 * H ^ 2 / (d ^ 2 * F ^ 2 * Q) + R * H ^ 3 / (d * F)) / (1 + a) ^ 7

theorem typeISecondPayment_physical_packet {d F J Q R S x M H a : ℝ}
    (hd : 1 ≤ d) (hF : 1 ≤ F) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hx : 0 < x) (hM : 0 < M) (ha : 0 ≤ a)
    (hshort : Q ^ 2 * S ≤ M) (hheight : H = 4 * F * Q * R * S * a / M) :
    typeISecondPaymentPhysicalPacket d F J Q R S x M H a * typeISecondPaymentGainSq Q R S ≤
      80 * J ^ 2 * F ^ 6 * typeISecondPaymentShape Q R S x M := by
  have hd0 : 0 < d := by linarith
  have hF0 : 0 < F := by linarith
  let B := Q ^ 8 * R ^ 4 * S / (x * M)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he : typeISecondPaymentPhysicalPacket d F J Q R S x M H a =
      16 * J ^ 2 * F ^ 4 * B * (a ^ 2 / (1 + a) ^ 7) / d ^ 5 +
      64 * J ^ 2 * F ^ 6 * B * (Q ^ 2 * S / M) * (a ^ 3 / (1 + a) ^ 7) / d ^ 4 := by
    rw [hheight]
    dsimp [typeISecondPaymentPhysicalPacket, B]
    field_simp
    ring
  have hF46 : F ^ (4 : ℕ) ≤ F ^ (6 : ℕ) := pow_le_pow_right₀ hF (by omega)
  have h₂ := typeISecondPayment_density_power ha 2 (by omega)
  have h₃ := typeISecondPayment_density_power ha 3 (by omega)
  have hq : Q ^ 2 * S / M ≤ 1 := (div_le_one hM).mpr hshort
  have hpacket : typeISecondPaymentPhysicalPacket d F J Q R S x M H a ≤ 80 * J ^ 2 * F ^ 6 * B := by
    rw [he]
    calc
      _ ≤ 16 * J ^ 2 * F ^ 6 * B + 64 * J ^ 2 * F ^ 6 * B := by
        apply add_le_add
        · calc
            _ ≤ 16 * J ^ 2 * F ^ 6 * B * 1 / 1 := by gcongr; exact one_le_pow₀ hd
            _ = _ := by ring
        · calc
            _ ≤ 64 * J ^ 2 * F ^ 6 * B * 1 * 1 / 1 := by gcongr; exact one_le_pow₀ hd
            _ = _ := by ring
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right hpacket (zero_le_one.trans (le_max_left _ _))).trans_eq (by
    unfold typeISecondPaymentShape typeISecondPaymentGainSq
    dsimp only [B]
    ring)

end

end Erdos287.PairPrimeMoment
