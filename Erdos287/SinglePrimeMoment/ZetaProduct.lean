import Erdos287.SinglePrimeMoment.EulerProduct

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients MaynardSieve ZeroMomentMellin EulerFactors

theorem totientEulerProduct_eq_zetaModel {k U D : ℕ} (hk : 1 ≤ k) (hU : 100 * k ^ 2 ≤ U)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    (∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p ((p : ℝ) - 1) z z') =
      (∏' p : OutsidePrime (preSieveModulus U D), localCorrection p ((p : ℝ) - 1) z z') *
        restrictedZetaModel (preSieveModulus U D) z z' := by
  have hc := correction_multipliable_of_injective hk hU
    (fun p : OutsidePrime (preSieveModulus U D) ↦ (p : ℕ)) Subtype.val_injective
    preSieveOutsidePrime_large (fun p ↦ (p : ℝ) - 1)
    (fun _ ↦ le_rfl) (fun _ ↦ by linarith) z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le)
  have hm := outside_primeModel_hasProd (preSieveModulus_pos U D).ne' z z' hz hz'
  have hp := hc.hasProd.mul hm
  have hfun : (fun p : OutsidePrime (preSieveModulus U D) ↦
      localCorrection p ((p : ℝ) - 1) z z' * primeModel p z z') =
      (fun p : OutsidePrime (preSieveModulus U D) ↦ primeLocalFactor p ((p : ℝ) - 1) z z') := by
    funext p
    exact div_mul_cancel₀ _ (primeModel_ne_zero (by exact_mod_cast p.property.1.two_le)
      z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le))
  rw [hfun] at hp
  exact hp.tprod_eq

theorem totientEulerProduct_zetaModel_error {k U D : ℕ} (hk : 1 ≤ k) (hU : 100 * k ^ 2 ≤ U)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    ‖(∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p ((p : ℝ) - 1) z z') /
      restrictedZetaModel (preSieveModulus U D) z z' - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U := by
  rw [totientEulerProduct_eq_zetaModel hk hU z z' hz hz',
    mul_div_cancel_right₀ _ (restrictedZetaModel_ne_zero z z' hz hz')]
  exact preSieve_correctionProduct_error hk hU D (fun p ↦ (p : ℝ) - 1)
    (fun _ ↦ le_rfl) (fun _ ↦ by linarith) z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le)

theorem markedPrimeFactor_eulerProduct_eq_zetaModel {k n U D : ℕ} (hn : 1 ≤ n)
    (hU : 100 * n ^ 2 ≤ U) {N : ℝ} (hN : 1 < N) (e : (Fin 1 ⊕ Fin n) ≃ Fin k) (s t : Fin k → ℝ) :
    (∏' p : OutsidePrime (preSieveModulus U D), markedPrimeFactor N (e (.inl 0)) p s t) =
      (∏' p : OutsidePrime (preSieveModulus U D), localCorrection p ((p : ℝ) - 1)
        (fun j ↦ mellinShift N (s (e (.inr j)))) (fun j ↦ mellinShift N (t (e (.inr j))))) *
        restrictedZetaModel (preSieveModulus U D)
          (fun j ↦ mellinShift N (s (e (.inr j)))) (fun j ↦ mellinShift N (t (e (.inr j)))) := by
  have hfun : (fun p : OutsidePrime (preSieveModulus U D) ↦ markedPrimeFactor N (e (.inl 0)) p s t) =
      (fun p : OutsidePrime (preSieveModulus U D) ↦ primeLocalFactor p ((p : ℝ) - 1)
        (fun j ↦ mellinShift N (s (e (.inr j)))) (fun j ↦ mellinShift N (t (e (.inr j))))) :=
    funext fun p ↦ markedPrimeFactor_eq_localFactor p.property.1 N e s t
  rw [hfun]
  exact totientEulerProduct_eq_zetaModel hn hU _ _
    (fun j ↦ BFMCoefficients.mellinShift_re_pos hN _) (fun j ↦ BFMCoefficients.mellinShift_re_pos hN _)

end

end Erdos287.SinglePrimeMoment
