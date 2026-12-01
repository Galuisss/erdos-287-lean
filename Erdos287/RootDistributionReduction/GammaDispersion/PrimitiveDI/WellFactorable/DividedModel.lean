import Mathlib.Tactic
namespace Erdos287.PairPrimeMoment

theorem sharedShort_divided_physical_model {R V b : ℝ} (hR : 0 < R) (hV : 0 < V)
    (b₁ b₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : 1 ≤ b)
    (hbb₁ : 2 * (b₁ : ℝ) ≤ b) (hbb₂ : 2 * (b₂ : ℝ) ≤ b) (doubleC : Bool) :
    let D := R / (2 * b₁)
    let C := (if doubleC then 2 else 1) * (R / (2 * b₂)) * V
    R / b ≤ D ∧ D ≤ b * R ∧ R * V / b ≤ C ∧ C ≤ b * R * V := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hb₁R : (1 : ℝ) ≤ b₁ := by exact_mod_cast hb₁
  have hb₂R : (1 : ℝ) ≤ b₂ := by exact_mod_cast hb₂
  have hden₁ : (0 : ℝ) < 2 * b₁ := by positivity
  have hden₂ : (0 : ℝ) < 2 * b₂ := by positivity
  have hDlo : R / b ≤ R / (2 * b₁) := div_le_div_of_nonneg_left hR.le hden₁ hbb₁
  have hDhi : R / (2 * b₁) ≤ b * R :=
    (div_le_self hR.le (by linarith only [hb₁R])).trans (le_mul_of_one_le_left hR.le hb)
  have hClo : R * V / b ≤ (R / (2 * b₂)) * V := by
    have he := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hR.le hden₂ hbb₂) hV.le
    convert he using 1 <;> ring
  have hChi : 2 * (R / (2 * b₂)) * V ≤ b * R * V := by
    have hh : R / (2 * b₂) ≤ R / 2 := div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith only [hb₂R])
    have he := mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ 2 * V by positivity)
    have hRR := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hR.le hb) hV.le
    nlinarith only [he, hRR]
  have hp : 0 ≤ (R / (2 * (b₂ : ℝ))) * V := by positivity
  have hdup : (R / (2 * (b₂ : ℝ))) * V ≤ 2 * (R / (2 * (b₂ : ℝ))) * V := by nlinarith only [hp]
  cases doubleC <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul]
  · exact ⟨hDlo, hDhi, hClo, hdup.trans hChi⟩
  · exact ⟨hDlo, hDhi, hClo.trans hdup, hChi⟩

theorem sharedShort_divided_physical_upper {R V : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V)
    (b₁ b₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (doubleC : Bool) :
    R / (2 * b₁) ≤ R ∧ (if doubleC then 2 else 1) * (R / (2 * b₂)) * V ≤ R * V := by
  have hb₁R : (1 : ℝ) ≤ b₁ := by exact_mod_cast hb₁
  have hb₂R : (1 : ℝ) ≤ b₂ := by exact_mod_cast hb₂
  have hD := div_le_self hR (show (1 : ℝ) ≤ 2 * b₁ by linarith only [hb₁R])
  have hbase : R / (2 * b₂) ≤ R / 2 := div_le_div_of_nonneg_left hR (by norm_num) (by linarith only [hb₂R])
  have he := mul_le_mul_of_nonneg_right hbase (show (0 : ℝ) ≤ 2 * V by positivity)
  have hC : 2 * (R / (2 * b₂)) * V ≤ R * V := by nlinarith only [he]
  have hp : 0 ≤ (R / (2 * (b₂ : ℝ))) * V := by positivity
  have hdup : (R / (2 * (b₂ : ℝ))) * V ≤ 2 * (R / (2 * (b₂ : ℝ))) * V := by nlinarith only [hp]
  cases doubleC <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul]
  · exact ⟨hD, hdup.trans hC⟩
  · exact ⟨hD, hC⟩

end Erdos287.PairPrimeMoment
