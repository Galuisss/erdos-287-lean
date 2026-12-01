import Erdos287.ClassicalDI.CorrectedBound.PhysicalSource

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory PairPrimeMoment DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false

theorem sourceGeometryBudget_square {U V P Q Cgeo D Y F E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hZ : 0 < (U * V) ^ 2 / P) :
    sourceGeometryBudget U V P Q Cgeo D Y F E hZ ^ 2 ≤
      5120000 * D ^ 2 * U ^ 2 * (V * P) *
        ((1 + P / (U * V)) * (1 + Q / (U * V))) * E +
      16 * (Real.exp 200) ^ 2 * (1 + Real.log (2 * Y)) ^ 2 *
        classicalGain (U * V) V Cgeo ^ 2 * D ^ 2 * U *
        firstMassBudget U V P ((U * V) ^ 2 / P) F hZ *
        (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E := by
  let H := holomorphicSourceBudget U V P Q D E
  let S := spectralFamilyBudget U V Q Cgeo D Y 1
    (firstMassBudget U V P ((U * V) ^ 2 / P) F hZ) E
  have hs : (H + S) ^ 2 ≤ 2 * H ^ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (H - S)]
  have hmass := firstMassBudget_nonneg hU hV hP hZ hF
  have hcoeff : 0 ≤ (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E := by positivity
  have hroot := Real.sq_sqrt (show 0 ≤ 2 * D ^ 2 * U *
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ by positivity)
  simp only [mul_pow] at hroot
  change (H + S) ^ 2 ≤ _
  apply hs.trans_eq
  dsimp only [H, S, holomorphicSourceBudget, spectralFamilyBudget]
  simp only [mul_pow, one_mul, mul_one,
    Real.sq_sqrt (mul_pos hV hP).le,
    Real.sq_sqrt (show 0 ≤ (1 + P / (U * V)) * (1 + Q / (U * V)) by positivity),
    Real.sq_sqrt hE, hroot,
    Real.sq_sqrt hcoeff]
  ring

theorem sourceGeometryBudget_factor_energy {U V P Q Cgeo D Y F E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hQ : 0 < Q) (hE : 0 ≤ E)
    (hZ : 0 < (U * V) ^ 2 / P) :
    sourceGeometryBudget U V P Q Cgeo D Y F E hZ =
      sourceGeometryBudget U V P Q Cgeo D Y F 1 hZ * Real.sqrt E := by
  unfold sourceGeometryBudget holomorphicSourceBudget spectralFamilyBudget
  rw [Real.sqrt_mul (show 0 ≤ (Real.exp 301000 + 100000000) *
    (1 + Q / (U * V)) by positivity)]
  simp only [mul_one, Real.sqrt_one]
  ring

end

end Erdos287.ClassicalDI.CorrectedBound
