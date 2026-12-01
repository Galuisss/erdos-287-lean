import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeScaledBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open DIBilinear DIAverage DIMellin

attribute [local irreducible] sieveDimension M26

theorem sharedShort_fixed_block_with_joined_energy_M26 {N Q R V U v D C P T Y E b H : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (κ : ℕ)
    (hQ : 0 < Q) (hR : 0 ≤ R) (hV : 0 < V) (hU : 1 < U) (hv : 1 ≤ v)
    (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hT : 0 ≤ T) (hY : 1 ≤ Y) (hb : 1 ≤ b)
    (hbN : b ≤ N ^ ((κ : ℝ) * DITail.omega)) (hYN : Y ≤ N ^ (3 : ℕ)) (hUVN : U * v ≤ N ^ (3 : ℕ))
    (hTL : T ≤ U * v) (hP₀L : 2 * v * C / D ≤ U * v)
    (hUl : Q * V ^ 2 ≤ b * U) (hUu : U ≤ b * Q * V ^ 2) (hvu : v ≤ b * Q)
    (hDu : D ≤ b * R) (hCu : C ≤ b * R * V) (hH : 0 ≤ H)
    (hE : E ≤ N ^ (10 * DITail.omega) * (V ^ 2 * H ^ 2 / Q ^ 2)) :
    Real.exp 4200000 * blockCoefficient U v P T Y D (naturalSourceGain 0 (2 * v * C / D) P)
        E (fixedLevelGain U (C / (2 * Real.pi))) ≤
      N ^ ((8 + 4 * (κ : ℝ)) * DITail.omega) * Q * R * V ^ (7 / 2 : ℝ) * H *
        max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by
  have hN0 := pos_of_M26_quarter_le hN
  have he := sharedShort_fixed_block_scaled_M26 (E := E) hN κ hQ hR hV hU hv hD hC hP hT hY hb hbN hYN hUVN
    hTL hP₀L hUl hUu hvu hDu hCu
  have hsqrt := sharedShort_joined_energy_sqrt hN0 hQ hV.le hH hE
  have hVp : V ^ (7 / 2 : ℝ) = V ^ (5 / 2 : ℝ) * V := by
    calc
      _ = V ^ ((5 / 2 : ℝ) + 1) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add hV, Real.rpow_one]
  have hNp : N ^ ((8 + 4 * (κ : ℝ)) * DITail.omega) =
      N ^ ((3 + 4 * (κ : ℝ)) * DITail.omega) * N ^ (5 * DITail.omega) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  apply he.trans
  calc
    _ ≤ N ^ ((3 + 4 * (κ : ℝ)) * DITail.omega) * Q ^ 2 * R * V ^ (5 / 2 : ℝ) *
        (N ^ (5 * DITail.omega) * V * H / Q) * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by gcongr
    _ = _ := by rw [hVp, hNp]; field_simp <;> ring

end
end Erdos287.PairPrimeMoment
