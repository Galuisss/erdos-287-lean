import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Mellin
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Columns

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical SchwartzMap FourierTransform

def typeIISharedOuterProfile (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) (M a : ℝ)
    (m : ℕ) (p : ℝ × ℝ) (z v : ℝ) : ℂ :=
  typeIISharedMellinKernel r g₁ g₂ M a m 0 p z v

theorem typeIIShared_kernel_eq_outer_column (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) (M a : ℝ)
    (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (m n h : ℕ) (p : ℝ × ℝ) (z v : ℝ) :
    typeIISharedMellinKernel r g₁ g₂ M a ((m : ℝ) - n) h p z v *
        maskedMellinMatrix mask β γ p.1 p.2 m n =
      if mask m n then typeIISharedOuterProfile r g₁ g₂ M a m p z v *
        mellinTwistedCoefficient p.1 β m *
          sharedShortFourierColumn (fun k => star (γ k)) (-2 * Real.pi * p.2) z (z * v) n h else 0 := by
  have hlog : star (physicalLogPhase (2 * Real.pi * p.2) n) = physicalLogPhase (-2 * Real.pi * p.2) n := by
    simpa only [star_one, one_mul] using typeIIShared_mellin_conjugate (fun _ => 1) p.2 n
  have he := typeIIShared_column_exponential m n h z v
  have he0 : typeIISharedExp 0 = 1 := by simp [typeIISharedExp]
  unfold maskedMellinMatrix
  split_ifs with hp
  · simp only [typeIISharedOuterProfile, typeIISharedMellinKernel, typeIISharedDoubleKernel,
      mellinTwistedCoefficient, star_mul, hlog, sharedShortFourierColumn,
      neg_zero, zero_mul, he0, one_mul]
    calc
      _ = (productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 * (((|a| : ℝ) : ℂ) *
          ((𝓕 (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2)))) (a * v)))) *
          (typeIISharedExp (-(h : ℝ) * z) * typeIISharedExp (((m : ℝ) - n) * z * v)) *
          ((physicalLogPhase (2 * Real.pi * p.1) m * β m) *
            (star (γ n) * physicalLogPhase (-2 * Real.pi * p.2) n)) := by ring
      _ = _ := by rw [he]; ring
  · simp only [mul_zero]

theorem typeIISharedOuterProfile_box_envelope (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (m : ℕ) (p : ℝ × ℝ) (z v : ℝ) :
    ‖typeIISharedOuterProfile DICutoff.order g₁ g₂ M (M * t / C) m p z v‖ ≤
      fixedSourceConstant ^ 2 * typeIFirstJointMellinWeight g₁ g₂ p.1 p.2 *
        typeIISharedBoxEnvelope 1 M T Cmin Cmax v :=
  typeIISharedMellinKernel_box_envelope g₁ g₂ hM hT hCmin hC hCC ht htt m 0 z v p

end
end Erdos287.PairPrimeMoment
