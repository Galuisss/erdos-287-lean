import Erdos287.ClassicalDI.TypeI.Gram.Minkowski
import Erdos287.ClassicalDI.TypeI.Gram.Density

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Set MeasureTheory Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem finiteClassSum (Cb Ns : Finset ℕ) (F : ℕ) [NeZero F]
    (G : ℕ → ℕ → ZMod F → ZMod F → ℝ) :
    (∑ c : Cb, ∑ n : Ns, ∑ α : ZMod F, ∑ β : ZMod F, G c n α β) =
      ∑ c ∈ Cb, ∑ n ∈ Ns, ∑ α : ZMod F, ∑ β : ZMod F, G c n α β := by
  rw [sum_coe_sort Cb (fun c : ℕ => ∑ n : Ns, ∑ α : ZMod F, ∑ β : ZMod F, G c n α β)]
  apply sum_congr rfl
  intro c _
  exact sum_coe_sort Ns (fun n : ℕ => ∑ α : ZMod F, ∑ β : ZMod F, G c n α β)

theorem finiteL2Norm_mul_unit {ι : Type*} [Fintype ι]
    (p z : ι → ℂ) (ρ : ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    finiteL2Norm (fun i => p i * z i * ρ) = ‖ρ‖ * finiteL2Norm z := by
  unfold finiteL2Norm
  simp only [norm_mul, hp, one_mul, mul_pow]
  rw [← sum_mul, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_sq (norm_nonneg ρ)]
  ring

def fourierBlockNorm (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ C₀ τ a : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (u : ℕ+) (Cb Ns : Finset ℕ) : ℝ :=
  Real.sqrt (∑ c ∈ Cb, ∑ n ∈ Ns, ∑ α : ZMod F, ∑ β : ZMod F,
    ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c A ((u : ℕ) * n)‖ ^ 2)

def mellinBlockNorm (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (u : ℕ+) (Cb Ns : Finset ℕ) : ℝ :=
  Real.sqrt (∑ c ∈ Cb, ∑ n ∈ Ns, classMellinSquare f d R₀ H₀ ξ R H F c A ((u : ℕ) * n))

def sourceDensityNorm (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ τ a : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (D C : ℝ) (u : ℕ+) : ℝ :=
  ∫ ξ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
    Real.sqrt (cutoffClassSource f d R₀ H₀ ξ R H F A D C u)

theorem fourierBlockNorm_mellin (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ C₀ τ a : ℝ)
    (R H : Finset ℕ)
    (hR : ∀ r ∈ R, (r : ℝ) / R₀ ∈ Icc (1 : ℝ) 2)
    (hH : ∀ h ∈ H, (h : ℝ) / H₀ ∈ Icc (1 : ℝ) 2)
    (F : ℕ) [NeZero F] (A : ℤ) (u : ℕ+) (Cb Ns : Finset ℕ)
    (hC : ∀ c ∈ Cb, (c : ℝ) / C₀ ∈ Icc (1 : ℝ) 2) :
    fourierBlockNorm f d R₀ H₀ C₀ τ a R H F A u Cb Ns ≤
      ∫ ξ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
        mellinBlockNorm f d R₀ H₀ ξ R H F A u Cb Ns := by
  let I := (↥Cb × ↥Ns) × (ZMod F × ZMod F)
  let z (ξ : ℝ) (i : I) := typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F i.2.1 i.2.2
    i.1.1 A ((u : ℕ) * i.1.2)
  let p (ξ : ℝ) (i : I) := geometricMellinPhase (-ξ) ((i.1.1 : ℝ) / C₀)
  let g (ξ : ℝ) (i : I) := p ξ i * z ξ i * typeIFirstMellinDensity DICutoff.order τ a ξ
  have hi (i : I) : Integrable (fun ξ => g ξ i) :=
    typeIFirstPrincipalMellinRow_density_integrable f d R₀ H₀ C₀ τ a R H F i.2.1 i.2.2 i.1.1 A _
  have he (i : I) : (∫ ξ : ℝ, g ξ i) =
      typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F i.2.1 i.2.2
        i.1.1 A ((u : ℕ) * i.1.2) :=
    (typeIFirstPrincipalFourierRow_mellin f d R₀ H₀ C₀ τ a R H hR hH F i.2.1 i.2.2
      i.1.1 (hC i.1.1 i.1.1.property) A _).symm
  have hleft : finiteL2Norm (fun i : I => ∫ ξ : ℝ, g ξ i) =
      fourierBlockNorm f d R₀ H₀ C₀ τ a R H F A u Cb Ns := by
    simp only [he, finiteL2Norm, fourierBlockNorm, I, Fintype.sum_prod_type]
    exact congrArg Real.sqrt (finiteClassSum Cb Ns F (fun c n α β =>
      ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c A ((u : ℕ) * n)‖ ^ 2))
  have hpoint (ξ : ℝ) : finiteL2Norm (g ξ) =
      ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
        mellinBlockNorm f d R₀ H₀ ξ R H F A u Cb Ns := by
    rw [show g ξ = fun i => p ξ i * z ξ i * typeIFirstMellinDensity DICutoff.order τ a ξ by rfl,
      finiteL2Norm_mul_unit (p ξ) (z ξ) _ (fun i => geometricMellinPhase_norm _ _)]
    simp only [finiteL2Norm, mellinBlockNorm, classMellinSquare, I, z, Fintype.sum_prod_type]
    exact congrArg (fun s : ℝ => ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ * Real.sqrt s)
      (finiteClassSum Cb Ns F (fun c n α β =>
        ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A ((u : ℕ) * n)‖ ^ 2))
  have hh := finiteL2Norm_integral_le g hi
  rw [hleft] at hh
  simpa only [hpoint] using hh

theorem fourierBlockNorm_le_sourceDensity (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ C₀ τ a : ℝ) (hR₀ : 0 < R₀) (hC₀ : 0 < C₀)
    (R H : Finset ℕ)
    (hR : ∀ r ∈ R, (r : ℝ) / R₀ ∈ Icc (1 : ℝ) 2)
    (hH : ∀ h ∈ H, (h : ℝ) / H₀ ∈ Icc (1 : ℝ) 2)
    (F : ℕ) [NeZero F] (A : ℤ) (u : ℕ+) {D : ℝ} (hD : 0 < D) (Cb Ns : Finset ℕ)
    (hC : ∀ c ∈ Cb, C₀ ≤ c ∧ (c : ℝ) ≤ 2 * C₀)
    (hNs : ∀ n ∈ Ns, D ≤ n ∧ (n : ℝ) ≤ 2 * D) :
    fourierBlockNorm f d R₀ H₀ C₀ τ a R H F A u Cb Ns ≤
      sourceDensityNorm f d R₀ H₀ τ a R H F A D C₀ u := by
  have hr (r : ℕ) (hr : r ∈ R) : 0 < r ∧ R₀ ≤ r := by
    have hh : R₀ ≤ r := by simpa only [one_mul] using (le_div_iff₀ hR₀).mp (hR r hr).1
    exact ⟨by exact_mod_cast hR₀.trans_le hh, hh⟩
  apply (fourierBlockNorm_mellin f d R₀ H₀ C₀ τ a R H hR hH F A u Cb Ns (fun c hc =>
    ⟨(le_div_iff₀ hC₀).mpr (by simpa only [one_mul] using (hC c hc).1),
      (div_le_iff₀ hC₀).mpr (hC c hc).2⟩)).trans
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => by unfold mellinBlockNorm; positivity)
    (density_sqrt_cutoff_integrable f d R₀ H₀ τ a hR₀.le R H hr F A D C₀ u)
  filter_upwards [] with ξ
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (classMellinSquare_complete f d R₀ H₀ ξ R H F A u hD hC₀ Cb Ns hC hNs))
    (norm_nonneg _)

end

end Erdos287.ClassicalDI.TypeI.Gram
