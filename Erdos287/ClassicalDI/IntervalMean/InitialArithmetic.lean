import Erdos287.ClassicalDI.IntervalMean.InitialAbsorption

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
set_option backward.isDefEq.respectTransparency false

def initialModulus (P Y : ℝ) : ℕ := ⌈1000000*(P*Y)⌉₊

lemma initialModulus_pos {P Y : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y) : 0 < initialModulus P Y := by
  apply Nat.ceil_pos.mpr
  positivity

lemma initialModulus_bound {P Y : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    (initialModulus P Y : ℝ)≤2000000*(P*Y) := by
  have hPY : 1≤P*Y := one_le_mul_of_one_le_of_one_le hP hY
  have hh := Nat.ceil_lt_add_one (by positivity : (0 : ℝ)≤1000000*(P*Y))
  dsimp [initialModulus]
  linarith

lemma initial_rectangle_size_bound {P Y : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y) {M : ℕ}
    (hM : (M : ℝ)≤2*P) :
    (M : ℝ)*M+initialModulus P Y≤2000000*P*(P+Y) := by
  have hh := initialModulus_bound hP hY
  have hs := mul_self_le_mul_self (Nat.cast_nonneg M) hM
  nlinarith [sq_nonneg P]

lemma initial_power_compare {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    (P*Y)^epsilon≤(2*L*P*Y)^epsilon := by
  apply Real.rpow_le_rpow (by positivity) _ epsilon_pos.le
  have hLP : 1≤L*P := one_le_mul_of_one_le_of_one_le hL hP
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (by positivity : 0≤P*Y)]

lemma initial_logarithm_le_power {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    1+Real.log (2*Y)≤(2*L*P*Y)^epsilon/epsilon := by
  have he := epsilon_pos
  have he1 : epsilon≤1 := by norm_num [epsilon,d]
  have hY0 : 0<2*Y := by positivity
  have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY0 epsilon)
  rw [Real.log_rpow hY0] at hh
  have hfirst : 1+Real.log (2*Y)≤(2*Y)^epsilon/epsilon := by
    apply (le_div_iff₀ he).mpr
    nlinarith
  apply hfirst.trans
  apply div_le_div_of_nonneg_right _ he.le
  apply Real.rpow_le_rpow (by positivity) _ he.le
  have hLP : 1≤L*P := one_le_mul_of_one_le_of_one_le hL hP
  nlinarith

theorem initial_rectangle_budget_absorption {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {M : ℕ} (hM : (M : ℝ)≤2*P) :
    (10 : ℝ)^15*(4*(divisorMaximum (initialModulus P Y) : ℝ)*
      (divisorMaximum (5*(initialModulus P Y)^2) : ℝ)*
      ((M : ℝ)*M+initialModulus P Y)*(1+Real.log (initialModulus P Y))^2) ≤
      (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
  let K := initialModulus P Y
  let Q := (divisorMaximum K : ℝ)*(divisorMaximum (5*K^2) : ℝ)*(1+Real.log K)^2
  have hK : 0<K := initialModulus_pos hP hY
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hPY : 1≤P*Y := one_le_mul_of_one_le_of_one_le hP hY
  have hC := initialConstant_pos
  have hshape := initial_rectangle_size_bound hP hY hM
  have hpaid : (10 : ℝ)^40*Q≤(initialConstant/1000)*(P*Y)^epsilon := by
    convert divisor_logarithmic_initial_absorption hPY hK (initialModulus_bound hP hY) using 1 <;>
      dsimp [Q,K] <;> ring
  calc
    _ = (4*(10 : ℝ)^15)*Q*((M : ℝ)*M+K) := by dsimp [Q,K]; ring
    _ ≤ (4*(10 : ℝ)^15)*Q*(2000000*P*(P+Y)) := by gcongr
    _ ≤ ((10 : ℝ)^40*Q)*P*(P+Y) := by
      have he : 4*(10 : ℝ)^15*2000000≤10^40 := by norm_num
      have hh := mul_le_mul_of_nonneg_right he (by positivity : 0≤Q*P*(P+Y))
      convert hh using 1 <;> ring
    _ ≤ ((initialConstant/1000)*(P*Y)^epsilon)*P*(P+Y) := by gcongr
    _ ≤ (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
      have hc : initialConstant/1000 ≤ initialConstant/32 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hc (initial_power_compare hL hP hY)
          (Real.rpow_nonneg (by positivity) _) (by positivity)) (by positivity)) (by positivity)

theorem initial_ordinary_budget_absorption {L P Y A : ℝ}
    (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y) (hA : 0≤A) (hAm : A≤2*P) :
    16*(1000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(L+P)*A) ≤
      (initialConstant/2)*(2*L*P*Y)^epsilon*P*(L+P+Y) := by
  have he := epsilon_pos
  have hC := initialConstant_pos
  have hR : 0≤(2*L*P*Y)^epsilon := by positivity
  have hcoe : 32*(10 : ℝ)^15*Real.exp 301200/epsilon ≤ initialConstant/2 := by
    apply le_trans _ regular_initial_absorption
    apply div_le_div_of_nonneg_right _ he.le
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  calc
    _ ≤ 16*(1000000000000000*Real.exp 301200*((2*L*P*Y)^epsilon/epsilon)*(L+P)*(2*P)) := by
      gcongr
      exact initial_logarithm_le_power hL hP hY
    _ = (32*(10 : ℝ)^15*Real.exp 301200/epsilon)*(2*L*P*Y)^epsilon*P*(L+P) := by ring
    _ ≤ (initialConstant/2)*(2*L*P*Y)^epsilon*P*(L+P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoe hR) (by positivity)) (by positivity)
    _ ≤ (initialConstant/2)*(2*L*P*Y)^epsilon*P*(L+P+Y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end Erdos287.ClassicalDI.IntervalMean
