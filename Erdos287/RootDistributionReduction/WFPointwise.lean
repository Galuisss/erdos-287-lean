import Erdos287.RootDistributionReduction.RhoConvolution

namespace Erdos287.PairPrimeMoment

noncomputable section

open FactorableUpper

theorem wellFactorable_norm_divisorPower {j : ℕ} {D : ℝ} {w : ArithmeticFunction ℂ}
    (hD : 1 ≤ D) (hw : DivisorWellFactorable j D w) (n : ℕ) :
    ‖w n‖ ≤ (n.divisors.card : ℝ) ^ (2 * j + 1) := by
  obtain ⟨f, g, heq, hf, hg, hfn, hgn⟩ := hw D 1 hD le_rfl (mul_one D)
  rw [heq]
  simpa only [two_mul] using norm_convolution_divisorPower f g j j hfn hgn n

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem actualFamily_rho_norm_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] (t : RosserFourierIndex N) (q : ℕ) :
    ‖(actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) q‖ ≤
      (q.divisors.card : ℝ) ^ (2 * 10 ^ 18 + 13) := by
  have hlevel : 1 ≤ N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by norm_num [DispersionExponents.sieveLevel, sieveDelta])
  simpa only [show 2 * (10 ^ 18 + 6) + 1 = 2 * 10 ^ 18 + 13 by norm_num] using
    wellFactorable_norm_divisorPower hlevel (actualFamily_rho_wellFactorable_M26 A e N hN L R t) q

end

end Erdos287.PairPrimeMoment
