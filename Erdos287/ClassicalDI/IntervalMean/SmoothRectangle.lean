import Erdos287.ClassicalDI.IntervalMean.TestSeparation
import Erdos287.ClassicalDI.IntervalMean.LevelMellinSum

/-! The concrete smooth Kloosterman rectangle is the Fourier integral of the actual twisted columns. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset SpectralProbe

set_option backward.isDefEq.respectTransparency false

def smoothRectangle (q : ℕ+) (Y : ℝ) (A B : ℤ) (M N : ℕ) : ℂ :=
  ∑ j ∈ range M, ∑ k ∈ range N,
    positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
      (Tests.phi Y (4 * Real.pi * Real.sqrt (((A : ℝ) + j) * ((B : ℝ) + k)) / (q : ℝ)) : ℂ)

theorem conjugated_rectangle_eq (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    star (positiveTwistedRectangle q A B M N (-t)) =
      ∑ j ∈ range M, ∑ k ∈ range N,
        logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k) *
          (by
            letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
            exact star (Kloosterman.sum (q : ℕ)
              ((A : ZMod (q : ℕ)) + (j : ZMod (q : ℕ)))
              ((B : ZMod (q : ℕ)) + (k : ZMod (q : ℕ))))) := by
  rw [positiveTwistedRectangle_eq_sum]
  simp only [star_sum, star_mul', star_logPhase, neg_neg]

theorem normalized_rectangle_eq (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    (∑ j ∈ range M, ∑ k ∈ range N,
      positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
        (logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k))) =
      (((q : ℕ) : ℂ)⁻¹) * star (positiveTwistedRectangle q A B M N (-t)) := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  rw [conjugated_rectangle_eq, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  unfold positiveKloostermanCoefficient SpectralProbe.positiveKloostermanCoefficient
  simp only [Int.cast_add, Int.cast_natCast, div_eq_mul_inv]
  ring

theorem normalized_rectangle_factor (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) (z : ℂ) :
    (∑ j ∈ range M, ∑ k ∈ range N,
      positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
        (z * logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k))) =
      (((q : ℕ) : ℂ)⁻¹) * z * star (positiveTwistedRectangle q A B M N (-t)) := by
  calc
    _ = z * (∑ j ∈ range M, ∑ k ∈ range N,
        positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
          (logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [normalized_rectangle_eq]; ring

theorem smoothRectangle_fourier {Y : ℝ} (hY : 0 < Y) (q : ℕ+) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (M N : ℕ) :
    smoothRectangle q Y A B M N =
      ∫ t : ℝ, (((q : ℕ) : ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
        star (positiveTwistedRectangle q A B M N (-(t / 2))) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hF (j k : ℕ) : Integrable (fun t : ℝ =>
      positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
        (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
          logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k))) :=
    (phi_fourier_integrable Y q ((A : ℝ) + j) ((B : ℝ) + k)).const_mul _
  calc
    _ = ∑ j ∈ range M, ∑ k ∈ range N, ∫ t : ℝ,
        positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
          (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
            logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k)) := by
      unfold smoothRectangle
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro k hk
      rw [phi_fourier_separation hY (by positivity) (by positivity) q, integral_const_mul]
    _ = ∫ t : ℝ, ∑ j ∈ range M, ∑ k ∈ range N,
        positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
          (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
            logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k)) := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hF j k))]
      apply sum_congr rfl
      intro j hj
      exact (integral_finsetSum _ (fun k _ => hF j k)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      calc
        _ = (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q)) *
            (∑ j ∈ range M, ∑ k ∈ range N,
              positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
                (logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k))) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          rw [mul_sum]
          apply sum_congr rfl
          intro k hk
          ring
        _ = _ := by rw [normalized_rectangle_eq]; ring

theorem smoothRectangle_fourier_integrable (Y : ℝ) (q : ℕ+) (A B : ℤ) (M N : ℕ) :
    Integrable (fun t : ℝ => (((q : ℕ) : ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
      star (positiveTwistedRectangle q A B M N (-(t / 2)))) := by
  have hF (j k : ℕ) : Integrable (fun t : ℝ =>
      positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ)) *
        (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
          logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k))) :=
    (phi_fourier_integrable Y q ((A : ℝ) + j) ((B : ℝ) + k)).const_mul _
  apply (integrable_finsetSum (range M) (fun j _ => integrable_finsetSum (range N) (fun k _ => hF j k))).congr
  apply Filter.Eventually.of_forall
  intro t
  simpa only [mul_assoc] using normalized_rectangle_factor q A B M N (t / 2)
    (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q))

end
end Erdos287.ClassicalDI.IntervalMean
