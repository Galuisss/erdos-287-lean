import Erdos287.SpectralKernel.Decay

namespace Erdos287.SpectralGap.Hecke

noncomputable section

/-- The actual real Fourier--K height profile, retaining the original `√y` normalisation. -/
def fourierKProfile (r : ℝ) (n : ℤ) (y : ℝ) : ℝ :=
  Real.sqrt y * SpectralKernel.K r (2 * Real.pi * ((n.natAbs : ℝ) * y))

lemma fourierKProfile_pos (r : ℝ) {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    0 < fourierKProfile r n y := by
  apply mul_pos (Real.sqrt_pos.mpr hy)
  apply SpectralKernel.K_pos
  have hnR : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  positivity

lemma fourierKProfile_mul_index (r : ℝ) {p : ℕ} (hp : 0 < p) (n : ℤ)
    {y : ℝ} (hy : 0 ≤ y) :
    fourierKProfile r ((p : ℤ) * n) (y / (p : ℝ)) =
      (Real.sqrt (p : ℝ))⁻¹ * fourierKProfile r n y := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have habs : ((((p : ℤ) * n).natAbs : ℕ) : ℝ) = (p : ℝ) * (n.natAbs : ℝ) := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
  have harg : 2 * Real.pi * (((((p : ℤ) * n).natAbs : ℕ) : ℝ) * (y / (p : ℝ))) =
      2 * Real.pi * ((n.natAbs : ℝ) * y) := by rw [habs]; field_simp
  rw [fourierKProfile, harg, Real.sqrt_div hy, fourierKProfile]
  ring

lemma fourierKProfile_div_index (r : ℝ) {p : ℕ} (hp : 0 < p) {n : ℤ} (hdvd : (p : ℤ) ∣ n)
    (y : ℝ) :
    fourierKProfile r (n / (p : ℤ)) ((p : ℝ) * y) =
      Real.sqrt (p : ℝ) * fourierKProfile r n y := by
  have ha := congrArg Int.natAbs (Int.ediv_mul_cancel hdvd)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
  have habs : ((n / (p : ℤ)).natAbs : ℝ) * (p : ℝ) = (n.natAbs : ℝ) := by exact_mod_cast ha
  have harg : 2 * Real.pi * (((n / (p : ℤ)).natAbs : ℝ) * ((p : ℝ) * y)) =
      2 * Real.pi * ((n.natAbs : ℝ) * y) := by
    calc
      _ = 2 * Real.pi * ((((n / (p : ℤ)).natAbs : ℝ) * (p : ℝ)) * y) := by ring
      _ = _ := by rw [habs]
  rw [fourierKProfile, harg, Real.sqrt_mul (Nat.cast_nonneg p), fourierKProfile]
  ring

end

end Erdos287.SpectralGap.Hecke
