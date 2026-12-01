import Erdos287.ZeroMomentMellin.FinsuppEuler
import Erdos287.ZeroMomentMellin.Fubini

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter

theorem state_products_summable {k : ℕ} (A : IntegerTemplate k) (U : ℕ) {N : ℝ}
    (hN : 1 < N) (s s' : Fin k → ℝ) :
    Summable (fun a : PrimeDecoration k (preSieveModulus U A.modulus) ↦
      decorationProduct (fun (p : OutsidePrime (preSieveModulus U A.modulus)) v ↦ stateWeight N p v s s') a) := by
  have hs := (crtDirichletTerm_decorations_norm_summable A U hN s s').of_norm
  have hW : (preSieveModulus U A.modulus : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (preSieveModulus_pos U A.modulus).ne'
  apply (hs.mul_left (preSieveModulus U A.modulus : ℂ)).congr
  intro a
  rw [crtDirichletTerm_assemble_product, ← mul_assoc, mul_inv_cancel₀ hW, one_mul]
  rfl

theorem primeDirichletFactors_hasProd {k : ℕ} (A : IntegerTemplate k) (U : ℕ) {N : ℝ}
    (hN : 1 < N) (s s' : Fin k → ℝ) :
    HasProd (fun p : OutsidePrime (preSieveModulus U A.modulus) ↦ primeDirichletFactor k N p s s')
      (∑' a : PrimeDecoration k (preSieveModulus U A.modulus),
        decorationProduct (fun (p : OutsidePrime (preSieveModulus U A.modulus)) v ↦ stateWeight N p v s s') a) := by
  classical
  have hp := hasProd_state_sums (fun (p : OutsidePrime (preSieveModulus U A.modulus)) v ↦ stateWeight N p v s s')
    (fun _ ↦ rfl) (state_products_summable A U hN s s')
  have hfun : (fun p : OutsidePrime (preSieveModulus U A.modulus) ↦ ∑ v : PrimeState k, stateWeight N p v s s') =
      (fun p : OutsidePrime (preSieveModulus U A.modulus) ↦ primeDirichletFactor k N p s s') :=
    funext fun p ↦ stateWeight_sum p.property.1 N s s'
  rwa [hfun] at hp

theorem crtDirichletTerm_tsum_eulerProduct {k : ℕ} (A : IntegerTemplate k) (U : ℕ) {N : ℝ}
    (hN : 1 < N) (s s' : Fin k → ℝ) :
    (∑' x : (Fin k → ℕ) × (Fin k → ℕ), crtDirichletTerm A U N x s s') =
      (preSieveModulus U A.modulus : ℂ)⁻¹ *
        ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p s s' := by
  rw [crtDirichletTerm_tsum_decorations]
  simp_rw [crtDirichletTerm_assemble_product]
  rw [tsum_mul_left]
  congr 1
  exact (primeDirichletFactors_hasProd A U hN s s').tprod_eq.symm

/-- The concrete zero-prime BFM main term as its complete Euler-product Mellin integral. -/
theorem zeroMomentMain_eq_eulerProduct_integral {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (A.zeroMomentMain U (BFMCoefficients.coefficients k h δ N hh hN) : ℂ) =
      (preSieveModulus U A.modulus : ℂ)⁻¹ *
        ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
          ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p z.1 z.2 := by
  rw [zeroMomentMain_eq_integral_tsum A U hh hN]
  simp_rw [crtDirichletTerm_tsum_eulerProduct A U hN]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  ring

end

end Erdos287.ZeroMomentMellin
