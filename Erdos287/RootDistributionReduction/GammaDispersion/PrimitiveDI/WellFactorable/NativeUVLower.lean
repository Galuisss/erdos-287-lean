import Mathlib.Tactic

namespace Erdos287.PairPrimeMoment

theorem sharedShort_native_uv_lower {L g d q₁ q₂ k a₁ a₂ Q V u v : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hd : 1 ≤ d) (hQ : 0 < Q) (hV : 0 < V)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hq₁ : Q ≤ q₁) (hq₂ : Q ≤ q₂) (hk : V ^ 2 ≤ k)
    (hab : a₁ * a₂ ≤ 2 * g * Q) (hprod : (u * v) * (a₁ * a₂) = L * g * d * q₁ * q₂ * k) :
    L * Q * V ^ 2 / 2 ≤ u * v := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hq₁0 : 0 < q₁ := hQ.trans_le hq₁
  have hq₂0 : 0 < q₂ := hQ.trans_le hq₂
  have hn : L * g * d * (Q * Q) * V ^ 2 ≤ L * g * d * (q₁ * q₂) * k := by gcongr
  calc
    _ ≤ L * d * Q * V ^ 2 / 2 := by
      gcongr
      exact le_mul_of_one_le_right hL.le hd
    _ = L * g * d * (Q * Q) * V ^ 2 / (2 * g * Q) := by field_simp <;> ring
    _ ≤ L * g * d * (Q * Q) * V ^ 2 / (a₁ * a₂) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos ha₁ ha₂) hab
    _ ≤ L * g * d * (q₁ * q₂) * k / (a₁ * a₂) := div_le_div_of_nonneg_right hn (mul_nonneg ha₁.le ha₂.le)
    _ = u * v := by
      apply (div_eq_iff (mul_pos ha₁ ha₂).ne').mpr
      nlinarith only [hprod]

theorem sharedShort_native_shell_uv_lower {L Q V U V₀ u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : 0 ≤ U) (hV₀ : 0 ≤ V₀)
    (hlo : L * Q * V ^ 2 / 2 ≤ u * v) (huU : u ≤ 2 * U) (hvV : v ≤ 2 * V₀) :
    L * Q * V ^ 2 / 8 ≤ U * V₀ := by
  have he := mul_le_mul huU hvV hv (by positivity : 0 ≤ 2 * U)
  nlinarith only [hlo, he]

theorem sharedShort_native_shell_uv_two {L Q V UV : ℝ}
    (hL : 1 ≤ L) (hQ : 1 ≤ Q) (hV : 8 ≤ V) (hUV : L * Q * V ^ 2 / 32 ≤ UV) : 2 ≤ UV := by
  have hLQ : 1 ≤ L * Q := one_le_mul_of_one_le_of_one_le hL hQ
  have hV2 : (64 : ℝ) ≤ V ^ 2 := by nlinarith only [hV]
  have he := mul_le_mul hLQ hV2 (by norm_num : (0 : ℝ) ≤ 64) (by positivity : 0 ≤ L * Q)
  nlinarith only [he, hUV]

theorem sharedShort_native_profile_level {Q R V U v D C b : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) (hV : 0 < V) (hb : 1 ≤ b) (hv : 0 ≤ v) (hD : 0 < D)
    (hUl : Q * V ^ 2 ≤ b * U) (hCu : C ≤ b * R * V) (hDl : R / b ≤ D)
    (hlarge : 2 * b ^ 3 ≤ Q * V) : 2 * v * C / D ≤ U * v := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hratio : C / D ≤ b ^ 2 * V := by
    calc
      _ ≤ (b * R * V) / D := div_le_div_of_nonneg_right hCu hD.le
      _ ≤ (b * R * V) / (R / b) := div_le_div_of_nonneg_left (by positivity) (div_pos hR hb0) hDl
      _ = _ := by field_simp <;> ring
  have hUb : 2 * b ^ 2 * V ≤ U := by
    have he := mul_le_mul_of_nonneg_right hlarge hV.le
    have hh : Q * V ^ 2 / b ≤ U := (div_le_iff₀ hb0).mpr (by nlinarith only [hUl])
    apply (le_trans _ hh)
    apply (le_div_iff₀ hb0).mpr
    nlinarith only [he]
  calc
    _ = v * (2 * (C / D)) := by ring
    _ ≤ v * (2 * (b ^ 2 * V)) := mul_le_mul_of_nonneg_left (by linarith only [hratio]) hv
    _ ≤ v * U := mul_le_mul_of_nonneg_left (by nlinarith only [hUb]) hv
    _ = _ := mul_comm _ _

end Erdos287.PairPrimeMoment
