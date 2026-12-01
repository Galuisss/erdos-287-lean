import Erdos287.ClassicalDI.Payment.TypeI
import Erdos287.ClassicalDI.CorrectedBound.Gain

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open CorrectedBound Payment

theorem scaled_correctedKSq {a U V W C D : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    a * correctedKSq U V W C D ≤ correctedKSq U V (a * W) C D := by
  have ha2a : a ^ 2 ≤ a := by nlinarith
  have ha21 : a ^ 2 ≤ 1 := ha2a.trans ha1
  have hfirst : a * (U * V + W) ≤ U * V + a * W := by
    nlinarith [mul_le_mul_of_nonneg_right ha1 (mul_nonneg hU hV)]
  have hsqrt : a * Real.sqrt ((U * V + W) * U) ≤
      Real.sqrt ((U * V + a * W) * U) := by
    have hrad0 : 0 ≤ (U * V + W) * U := by positivity
    have hrad1 : 0 ≤ (U * V + a * W) * U := by positivity
    apply (sq_le_sq₀ (mul_nonneg ha0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hrad0, Real.sq_sqrt hrad1]
    have h₁ := mul_le_mul_of_nonneg_right ha21 (show 0 ≤ U * V * U by positivity)
    have h₂ := mul_le_mul_of_nonneg_right ha2a (show 0 ≤ W * U by positivity)
    nlinarith only [h₁, h₂]
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfirst (mul_nonneg hC hV))
    (show 0 ≤ C + D * U by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ C ^ 2 * D * V by positivity)
  unfold correctedKSq
  nlinarith only [h₁, h₂]

theorem typeI_KSq_majorant {Q R S M x H : ℝ}
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 < M) (hx : 0 < x)
    (hH : 0 ≤ H) (hHR : H ≤ Q * R) :
    correctedKSq Q (R ^ 2) (R * H) S (x / M) ≤
      2 * Q * R ^ 4 * S ^ 2 + 2 * Q ^ 2 * R ^ 4 * S * x / M +
        2 * Q * R ^ 3 * S ^ 2 * x / M + x ^ 2 * Q * R * H / M ^ 2 := by
  have hW : R * H ≤ Q * R ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hHR hR]
  have hadd : Q * R ^ 2 + R * H ≤ 2 * Q * R ^ 2 := by linarith
  have hsqrt : Real.sqrt ((Q * R ^ 2 + R * H) * Q) ≤ 2 * Q * R := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · have hh := mul_le_mul_of_nonneg_right hadd hQ
      nlinarith [sq_nonneg (Q * R)]
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hadd (show 0 ≤ S * R ^ 2 by positivity))
    (show 0 ≤ S + x / M * Q by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ S ^ 2 * (x / M) * R ^ 2 by positivity)
  unfold correctedKSq
  apply (add_le_add (add_le_add h₁ h₂) (le_refl ((x / M) ^ 2 * (R * H) * Q))).trans_eq
  ring

theorem typeI_KSq_four_terms {Q R S M x H : ℝ}
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 < M) (hx : 0 < x)
    (hH : 0 ≤ H) (hHR : H ≤ Q * R) (hnatural : H ≤ Q * R * S / M) :
    Q ^ 3 / x ^ 2 * correctedKSq Q (R ^ 2) (R * H) S (x / M) ≤
      2 * typeIFourthSum Q R S M x := by
  have hK := typeI_KSq_majorant hQ hR hS hM hx hH hHR
  have hlast := mul_le_mul_of_nonneg_left hnatural
    (show 0 ≤ x ^ 2 * Q * R / M ^ 2 by positivity)
  have hm : x ^ 2 * Q * R * H / M ^ 2 ≤ x ^ 2 * Q ^ 2 * R ^ 2 * S / M ^ 3 := by
    convert hlast using 1 <;> ring
  apply (mul_le_mul_of_nonneg_left
    (hK.trans (add_le_add le_rfl hm)) (show 0 ≤ Q ^ 3 / x ^ 2 by positivity)).trans
  have hexact : Q ^ 3 / x ^ 2 *
      (2 * Q * R ^ 4 * S ^ 2 + 2 * Q ^ 2 * R ^ 4 * S * x / M +
        2 * Q * R ^ 3 * S ^ 2 * x / M + x ^ 2 * Q ^ 2 * R ^ 2 * S / M ^ 3) =
      2 * typeIFourthSum Q R S M x - Q ^ 5 * R ^ 2 * S / M ^ 3 := by
    unfold typeIFourthSum
    field_simp
    <;> ring
  rw [hexact]
  exact sub_le_self _ (by positivity)

theorem typeI_KSq_four_terms_weighted {a Q R S M x H : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 < M) (hx : 0 < x)
    (hH : 0 ≤ H) (hHR : H ≤ Q * R) (hnatural : a * H ≤ Q * R * S / M) :
    a * (Q ^ 3 / x ^ 2 * correctedKSq Q (R ^ 2) (R * H) S (x / M)) ≤
      2 * typeIFourthSum Q R S M x := by
  have hK := scaled_correctedKSq ha0 ha1 hQ (sq_nonneg R) (mul_nonneg hR hH) hS
    (div_nonneg hx.le hM.le)
  have haH : a * H ≤ Q * R :=
    ((mul_le_mul_of_nonneg_right ha1 hH).trans_eq (one_mul H)).trans hHR
  have hbase := typeI_KSq_four_terms hQ hR hS hM hx (mul_nonneg ha0 hH) haH hnatural
  have hh := mul_le_mul_of_nonneg_left hK (show 0 ≤ Q ^ 3 / x ^ 2 by positivity)
  calc
    _ = Q ^ 3 / x ^ 2 * (a * correctedKSq Q (R ^ 2) (R * H) S (x / M)) := by ring
    _ ≤ Q ^ 3 / x ^ 2 * correctedKSq Q (R ^ 2) (a * (R * H)) S (x / M) := hh
    _ = Q ^ 3 / x ^ 2 * correctedKSq Q (R ^ 2) (R * (a * H)) S (x / M) := by
      rw [show a * (R * H) = R * (a * H) by ring]
    _ ≤ _ := hbase

theorem naturalHeightRatio_square {Hnat H : ℝ}
    (hHnat : 0 ≤ Hnat) (hH : 0 < H) (hHH : Hnat ≤ H) :
    0 ≤ (Hnat / H) ^ (2 : ℕ) ∧ (Hnat / H) ^ (2 : ℕ) ≤ 1 ∧
      (Hnat / H) ^ (2 : ℕ) * H ≤ Hnat := by
  have hr0 := div_nonneg hHnat hH.le
  have hr1 : Hnat / H ≤ 1 := (div_le_one hH).mpr hHH
  have hrs : (Hnat / H) ^ (2 : ℕ) ≤ Hnat / H := by nlinarith
  refine ⟨sq_nonneg _, hrs.trans hr1, ?_⟩
  exact (mul_le_mul_of_nonneg_right hrs hH.le).trans_eq (div_mul_cancel₀ _ hH.ne')

theorem correctedKSq_physical_model {b Q R S M x H U V W C D : ℝ}
    (hb : 1 ≤ b) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 < M) (hx : 0 ≤ x) (hH : 0 ≤ H)
    (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) (hW0 : 0 ≤ W) (hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hU : U ≤ b * Q) (hV : V ≤ b * R ^ 2) (hW : W ≤ b * R * H)
    (hC : C ≤ b * S) (hD : D ≤ b * (x / M)) :
    correctedKSq U V W C D ≤ b ^ 6 * correctedKSq Q (R ^ 2) (R * H) S (x / M) := by
  have hb0 := zero_le_one.trans hb
  have hb2 : b ≤ b ^ 2 := le_self_pow₀ hb (by decide : (2 : ℕ) ≠ 0)
  have hW2 : W ≤ b ^ 2 * (R * H) :=
    hW.trans (by nlinarith [mul_le_mul_of_nonneg_right hb2 (mul_nonneg hR hH)])
  have hsum : U * V + W ≤ b ^ 2 * (Q * R ^ 2 + R * H) := by
    have huv := mul_le_mul hU hV hV0 (mul_nonneg hb0 hQ)
    nlinarith only [huv, hW2]
  have hother : C + D * U ≤ b ^ 2 * (S + x / M * Q) := by
    have hdu := mul_le_mul hD hU hU0 (mul_nonneg hb0 (div_nonneg hx hM.le))
    have hcs := hC.trans (mul_le_mul_of_nonneg_right hb2 hS)
    nlinarith only [hdu, hcs]
  have hsqrt : Real.sqrt ((U * V + W) * U) ≤ b ^ 2 * Real.sqrt ((Q * R ^ 2 + R * H) * Q) := by
    have hrad0 : 0 ≤ (Q * R ^ 2 + R * H) * Q := by positivity
    have hrad : (U * V + W) * U ≤ b ^ 4 * ((Q * R ^ 2 + R * H) * Q) := by
      have hh := mul_le_mul hsum hU hU0 (show 0 ≤ b ^ 2 * (Q * R ^ 2 + R * H) by positivity)
      have hb34 := pow_le_pow_right₀ hb (by decide : (3 : ℕ) ≤ 4)
      have hh' := mul_le_mul_of_nonneg_right hb34 hrad0
      nlinarith only [hh, hh']
    apply (Real.sqrt_le_sqrt hrad).trans_eq
    rw [Real.sqrt_mul (pow_nonneg hb0 _)]
    have hbsq : Real.sqrt (b ^ (4 : ℕ)) = b ^ (2 : ℕ) := by
      rw [show b ^ (4 : ℕ) = (b ^ (2 : ℕ)) ^ 2 by ring, Real.sqrt_sq (sq_nonneg b)]
    rw [hbsq]
  have hfirst : C * V * (U * V + W) * (C + D * U) ≤
      b ^ 6 * (S * R ^ 2 * (Q * R ^ 2 + R * H) * (S + x / M * Q)) := by
    calc
      _ ≤ (b * S) * (b * R ^ 2) * (b ^ 2 * (Q * R ^ 2 + R * H)) *
          (b ^ 2 * (S + x / M * Q)) := by gcongr
      _ = _ := by ring
  have hsecond : C ^ 2 * D * V * Real.sqrt ((U * V + W) * U) ≤
      b ^ 6 * (S ^ 2 * (x / M) * R ^ 2 * Real.sqrt ((Q * R ^ 2 + R * H) * Q)) := by
    calc
      _ ≤ (b * S) ^ 2 * (b * (x / M)) * (b * R ^ 2) *
          (b ^ 2 * Real.sqrt ((Q * R ^ 2 + R * H) * Q)) := by gcongr
      _ = _ := by ring
  have hthird : D ^ 2 * W * U ≤ b ^ 6 * ((x / M) ^ 2 * (R * H) * Q) := by
    calc
      _ ≤ (b * (x / M)) ^ 2 * (b ^ 2 * (R * H)) * (b * Q) := by gcongr
      _ = b ^ 5 * ((x / M) ^ 2 * (R * H) * Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide : (5 : ℕ) ≤ 6)) (by positivity)
  unfold correctedKSq
  nlinarith only [hfirst, hsecond, hthird]

end
end Erdos287.ClassicalDI.TypeI
