import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Rows

namespace Erdos287.PairPrimeMoment

noncomputable section

 theorem typeIFirst_fourier_argument_scaled (ε M F d R H C r h c : ℝ)
    (hF : F ≠ 0) (hd : d ≠ 0) (hR : R ≠ 0) (hH : H ≠ 0) (hC : C ≠ 0)
    (hr : r ≠ 0) (hc : c ≠ 0) :
    M * (ε * h / (F * d ^ 2 * r * c)) =
      (ε * M * H / (F * d ^ 2 * R * C)) * (h / H) / ((r / R) * (c / C)) := by
  field_simp [hF, hd, hR, hH, hC, hr, hc]
  <;> ring

 theorem typeIFirst_fourier_weight_scaled (F d r c : ℕ) (R M : ℝ)
    (hF : 0 < F) (hd : 0 < d) (hr : 0 < r) (hc : 0 < c) (hR : R ≠ 0) :
    ((F : ℂ) * (d : ℂ) ^ 2 * r * c)⁻¹ * (M : ℂ) =
      ((M / ((F : ℝ) * d ^ 2 * R * c) : ℝ) : ℂ) * ((R / (r : ℝ) : ℝ) : ℂ) := by
  have hF0 : (F : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  push_cast
  field_simp [hF0, hd0, hr0, hc0, hR0]
  <;> ring

end

end Erdos287.PairPrimeMoment
