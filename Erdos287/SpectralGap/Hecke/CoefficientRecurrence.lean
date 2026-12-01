import Erdos287.SpectralGap.Hecke.CoefficientShape
import Erdos287.SpectralGap.Hecke.CoefficientScaling
import Erdos287.SpectralGap.Hecke.SmoothAction
import Erdos287.TauCetiPort.Hecke.FourierSmooth

namespace Erdos287.SpectralGap.Hecke

open MaassPoincare SpectralProbe

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The original probe-normalised Fourier coefficients of a genuine native Hecke eigenvector
satisfy the exact good-prime recurrence. -/
theorem surfaceEigenvector_hecke_fullCoefficient {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (F : smoothL2Domain N) (hF : smoothL2Embedding N F = u.val)
    (chi : ℂ) (hT : heckeCorrespondence hN hp.pos u.val = chi • u.val)
    {n : ℤ} (hn : n ≠ 0) :
    chi * exceptionalCoefficient hN u.val r n =
      exceptionalCoefficient hN u.val r ((p : ℤ) * n) +
        if (p : ℤ) ∣ n then exceptionalCoefficient hN u.val r (n / (p : ℤ)) else 0 := by
  let ρ : ℤ → ℂ := exceptionalCoefficient hN u.val r
  let s : ℂ := Real.sqrt (p : ℝ)
  let K : ℂ := fourierKProfile r n 1
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos))
  have hsq : s ^ 2 = (p : ℂ) := by
    change (Real.sqrt (p : ℝ) : ℂ) ^ 2 = (p : ℂ)
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
  have hK : K ≠ 0 := Complex.ofReal_ne_zero.mpr (fourierKProfile_pos r hn (by norm_num)).ne'
  have hcoef (m : ℤ) (hm : m ≠ 0) (y : ℝ) (hy : 0 < y) :
      heightFourierCoefficient F.val m y = ρ m * (fourierKProfile r m y : ℂ) := by
    rw [smoothEigenvector_fourier_fullCoefficient hN u hr hr' heig F hF hm hy]
    simp only [fourierKProfile, Complex.ofReal_mul]
    ring
  have hS : smoothHeckeCorrespondence hN hp.pos F = chi • F := by
    apply smoothL2Embedding_injective N
    rw [smoothHeckeCorrespondence_embedding, map_smul, hF]
    exact hT
  have he := TauCetiPort.Hecke.smoothHecke_heightFourierCoefficient hN hp hpN F n
    (y := 1) (by norm_num)
  rw [hS] at he
  change heightFourierCoefficient (fun z => chi * F.val z) n 1 = _ at he
  have hc : heightFourierCoefficient (fun z => chi * F.val z) n 1 =
      chi * heightFourierCoefficient F.val n 1 := by
    unfold heightFourierCoefficient
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul chi _
  rw [hc, hcoef n hn 1 (by norm_num)] at he
  have hpn : (p : ℤ) * n ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne_zero) hn
  rw [hcoef ((p : ℤ) * n) hpn (1 / (p : ℝ)) (by positivity),
    fourierKProfile_mul_index r hp.pos n (by norm_num : (0 : ℝ) ≤ 1)] at he
  have hfirst : (if (p : ℤ) ∣ n then heightFourierCoefficient F.val (n / (p : ℤ)) (p : ℝ) else 0) =
      s * (if (p : ℤ) ∣ n then ρ (n / (p : ℤ)) else 0) * K := by
    by_cases hd : (p : ℤ) ∣ n
    · have hdiv : n / (p : ℤ) ≠ 0 := by
        intro hz
        have hh := Int.ediv_mul_cancel hd
        rw [hz, zero_mul] at hh
        exact hn hh.symm
      rw [if_pos hd, if_pos hd, hcoef (n / (p : ℤ)) hdiv (p : ℝ) (by exact_mod_cast hp.pos)]
      have hprof := fourierKProfile_div_index r hp.pos hd 1
      simp only [mul_one] at hprof
      rw [hprof, Complex.ofReal_mul]
      ring
    · simp only [if_neg hd, mul_zero, zero_mul]
  simp only [mul_one] at he
  rw [hfirst, Complex.ofReal_mul, Complex.ofReal_inv] at he
  change chi * (ρ n * K) = s⁻¹ *
    (s * (if (p : ℤ) ∣ n then ρ (n / (p : ℤ)) else 0) * K + (p : ℂ) * (ρ ((p : ℤ) * n) * (s⁻¹ * K))) at he
  rw [← hsq] at he
  have ha : s⁻¹ * (s * (if (p : ℤ) ∣ n then ρ (n / (p : ℤ)) else 0) * K +
      s ^ 2 * (ρ ((p : ℤ) * n) * (s⁻¹ * K))) =
      (ρ ((p : ℤ) * n) + if (p : ℤ) ∣ n then ρ (n / (p : ℤ)) else 0) * K := by
    field_simp [hs]
    ring
  rw [ha, ← mul_assoc] at he
  exact mul_right_cancel₀ hK he

end

end Erdos287.SpectralGap.Hecke
