import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorScaling
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped Classical SchwartzMap FourierTransform

theorem sharedCommonExpanded_dilatedPeriod (Δ q₁ q₂ r₁ r₂ s J q d dL dR : ℕ)
    (hd : d = dL * dR) (hperiod : Δ * (q₁ * r₁) * (q₂ * r₂) * s = J * q) :
    Δ * ((q₁ * dR) * r₁) * ((q₂ * dL) * r₂) * s = J * (d * q) := by
  calc
    _ = d * (Δ * (q₁ * r₁) * (q₂ * r₂) * s) := by rw [hd]; ring
    _ = d * (J * q) := by rw [hperiod]
    _ = _ := by ring

def sharedWFFullProfileIntegrand (Δ q₁ q₂ r₁ r₂ s m n J t : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero m]
    (a b₁ b₂ base h : ℤ) (rPhi r : ℕ) (M C : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (β γ : ℕ → ℂ) (p : ℝ × ℝ) (z v : ℝ) : ℂ :=
  (typeIISharedTranslatedMellinKernel rPhi (typeILogWindowSchwartz r hw hL hR)
    (typeILogWindowSchwartz r hw hL hR) ((a : ℝ) / ((J : ℝ) * M * m)) M (M * t / C)
    ((m : ℝ) - n) h p z v * maskedMellinMatrix (fun _ _ ↦ True) β γ p.1 p.2 m n) *
    Kloosterman.reciprocalPhase ((q₂ * r₂) * m) (h * a * t)
      (((Δ * (q₁ * r₁) * n : ℕ) : ZMod ((q₂ * r₂) * m))) *
    sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ m a b₁ b₂ base h s n

theorem sharedWF_pairProduct_common_profile (Δ q₁ q₂ r₁ r₂ s m n J q t d dL dR : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero m] [NeZero dL] [NeZero dR]
    (hJ : 0 < J) (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) (hd : 0 < d)
    (hdLR : d = dL * dR) (hperiod : Δ * (q₁ * r₁) * (q₂ * r₂) * s = J * q)
    (a b₁ b₂ base h : ℤ) (rPhi r : ℕ) {M w L R C U : ℝ}
    (hM : 0 < M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hC : 0 < C)
    (hδ : |(a : ℝ) / ((J : ℝ) * ((d : ℝ) * M) * m)| ≤ 1 / 4)
    (hU : 6 * M / (C * s) ≤ U) (hqs : (q : ℝ) = C * s)
    (hn : 0 < n) (hgap : (m : ℝ) - n = (t : ℝ) * s) (β γ : ℕ → ℂ) :
    β (d * m) * star (γ (d * n)) * (q : ℂ)⁻¹ *
      (𝓕 (pairProductSchwartz rPhi r hM w L R w L R (d * m) (d * n))) ((h : ℝ) / q) *
      sharedWFFullExpression Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n a b₁ b₂ base t h =
      ∫ p : ℝ × ℝ, (∫ z in Ioc 0 U, ∫ v : ℝ,
        sharedWFFullProfileIntegrand Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n J t
          a b₁ b₂ base h rPhi r ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
          (fun k ↦ β (d * k)) (fun k ↦ γ (d * k)) p z v) ∂(volume.prod volume) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hMs : 0 < (d : ℝ) * M := mul_pos hdR hM
  have hCs : 0 < (d : ℝ) * C := mul_pos hdR hC
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hqs' : ((d * q : ℕ) : ℝ) = ((d : ℝ) * C) * s := by
    rw [Nat.cast_mul, hqs]
    ring
  have hU' : 6 * ((d : ℝ) * M) / (((d : ℝ) * C) * s) ≤ U := by
    have he : 6 * ((d : ℝ) * M) / (((d : ℝ) * C) * s) = 6 * M / (C * s) := by
      field_simp [hdR.ne', hC.ne', hsR.ne'] <;> ring
    rw [he]
    exact hU
  have hp := sharedWF_pairProduct_full_profile Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n J (d * q) t
    hJ (Nat.mul_pos hd hq) hs ht (sharedCommonExpanded_dilatedPeriod Δ q₁ q₂ r₁ r₂ s J q d dL dR hdLR hperiod)
    a b₁ b₂ base h rPhi r hMs hw hL hR hCs hδ hU' hqs' hn hgap
    (fun k ↦ β (d * k)) (fun k ↦ γ (d * k))
  have hf : (q : ℂ)⁻¹ *
      (𝓕 (pairProductSchwartz rPhi r hM w L R w L R (d * m) (d * n))) ((h : ℝ) / q) =
        ((d * q : ℕ) : ℂ)⁻¹ *
          (𝓕 (pairProductSchwartz rPhi r hMs w L R w L R m n)) ((h : ℝ) / ((d * q : ℕ) : ℝ)) := by
    simpa only [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast] using
      pairProductSchwartz_common_fourier_period rPhi r hM w L R w L R d m n hd q h
  calc
    _ = (β (d * m) * star (γ (d * n))) *
        ((q : ℂ)⁻¹ * (𝓕 (pairProductSchwartz rPhi r hM w L R w L R (d * m) (d * n))) ((h : ℝ) / q)) *
        sharedWFFullExpression Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n a b₁ b₂ base t h := by ring
    _ = (β (d * m) * star (γ (d * n))) *
        (((d * q : ℕ) : ℂ)⁻¹ * (𝓕 (pairProductSchwartz rPhi r hMs w L R w L R m n)) ((h : ℝ) / ((d * q : ℕ) : ℝ))) *
        sharedWFFullExpression Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n a b₁ b₂ base t h := by rw [hf]
    _ = _ := by
      unfold sharedWFFullProfileIntegrand
      convert hp using 1 <;> ring

end

end Erdos287.PairPrimeMoment
