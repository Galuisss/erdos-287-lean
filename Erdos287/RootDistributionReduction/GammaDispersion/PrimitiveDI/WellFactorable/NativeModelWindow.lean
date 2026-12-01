import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeUVLower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos287.PairPrimeMoment

 theorem sharedShort_native_model_upper {N b Q V R U v D C : ℝ}
    (hN : 1 ≤ N) (hb0 : 0 ≤ b) (hb : b ≤ N ^ (1 / 1000 : ℝ))
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ N ^ (1 / 1000 : ℝ))
    (hV0 : 0 ≤ V) (hV : V ≤ N ^ (1 / 3 : ℝ)) (hR0 : 0 ≤ R) (hR : R ≤ N ^ (27 / 50 : ℝ))
    (hU : U ≤ b * Q * V ^ 2) (hv0 : 0 ≤ v) (hv : v ≤ b * Q) (hD : D ≤ b * R) (hC : C ≤ b * R * V) :
    U ≤ N ∧ v ≤ N ∧ D ≤ N ∧ C ≤ N ∧ U * v ≤ N := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have huP : U ≤ N ^ (2 / 3 + 2 / 1000 : ℝ) := by
    calc
      _ ≤ b * Q * V ^ 2 := hU
      _ ≤ (N ^ (1 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ)) * (N ^ (1 / 3 : ℝ)) ^ 2 := by gcongr
      _ = _ := by rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
  have hvP : v ≤ N ^ (2 / 1000 : ℝ) := by
    calc
      _ ≤ b * Q := hv
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  have hdP : D ≤ N ^ (27 / 50 + 1 / 1000 : ℝ) := by
    calc
      _ ≤ b * R := hD
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (27 / 50 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  have hcP : C ≤ N ^ (27 / 50 + 1 / 3 + 1 / 1000 : ℝ) := by
    calc
      _ ≤ b * R * V := hC
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (27 / 50 : ℝ) * N ^ (1 / 3 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
  have he (a : ℝ) (ha : a ≤ 1) : N ^ a ≤ N := by simpa using Real.rpow_le_rpow_of_exponent_le hN ha
  refine ⟨huP.trans (he _ (by norm_num)), hvP.trans (he _ (by norm_num)), hdP.trans (he _ (by norm_num)),
    hcP.trans (he _ (by norm_num)), ?_⟩
  calc
    _ ≤ N ^ (2 / 3 + 2 / 1000 : ℝ) * N ^ (2 / 1000 : ℝ) :=
      mul_le_mul huP hvP hv0 (Real.rpow_nonneg hN0.le _)
    _ = N ^ (2 / 3 + 4 / 1000 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
    _ ≤ N := he _ (by norm_num)

 theorem sharedShort_native_model_lower {N b V R D C : ℝ}
    (hN : 1 ≤ N) (hb0 : 0 < b) (hb : b ≤ N ^ (1 / 1000 : ℝ))
    (hV : 1 ≤ V) (hR : N ^ (1 / 5 : ℝ) ≤ R) (hD : R / b ≤ D) (hC : R * V / b ≤ C) :
    1 ≤ D ∧ N ^ (1 / 10000 : ℝ) ≤ C := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hR0 := (Real.rpow_pos_of_pos hN0 _).trans_le hR
  have hratio : N ^ (1 / 5 - 1 / 1000 : ℝ) ≤ R / b := by
    calc
      _ = N ^ (1 / 5 : ℝ) / N ^ (1 / 1000 : ℝ) := Real.rpow_sub hN0 _ _
      _ ≤ R / b := div_le_div₀ hR0.le hR hb0 hb
  have hRVC : R / b ≤ C := by
    apply (div_le_div_of_nonneg_right (le_mul_of_one_le_right hR0.le hV) hb0.le).trans hC
  exact ⟨(Real.one_le_rpow hN (by norm_num : (0 : ℝ) ≤ 1 / 5 - 1 / 1000)).trans (hratio.trans hD),
    (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 5 - 1 / 1000)).trans (hratio.trans hRVC)⟩

 theorem sharedShort_native_model_profile {N b Q V R U v D C : ℝ}
    (hN : 1 ≤ N) (hfixed : 2 ≤ N ^ (1 / 1000 : ℝ)) (hb : 1 ≤ b) (hbN : b ≤ N ^ (1 / 1000 : ℝ))
    (hQ : 1 ≤ Q) (hV : N ^ (1 / 25 : ℝ) ≤ V) (hR : 0 < R) (hv : 0 ≤ v) (hD : 0 < D)
    (hUl : Q * V ^ 2 ≤ b * U) (hCu : C ≤ b * R * V) (hDl : R / b ≤ D) :
    2 * v * C / D ≤ U * v := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hV0 := (Real.rpow_pos_of_pos hN0 _).trans_le hV
  apply sharedShort_native_profile_level (zero_lt_one.trans_le hQ) hR hV0 hb hv hD hUl hCu hDl
  calc
    _ ≤ N ^ (1 / 1000 : ℝ) * (N ^ (1 / 1000 : ℝ)) ^ 3 := by gcongr
    _ = N ^ (4 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]; norm_num
    _ ≤ N ^ (1 / 25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ ≤ V := hV
    _ ≤ Q * V := le_mul_of_one_le_left hV0.le hQ

end Erdos287.PairPrimeMoment
