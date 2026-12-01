import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedScale
import Erdos287.RootDistributionReduction.PoissonRatioMellin
import Erdos287.RootDistributionReduction.ModerateTypeI.LogProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

def typeIFirstFourierProfile (r : ℕ) (τ a u : ℝ) : ℂ :=
  DICutoff.schwartzPhi r (u / 2 + 2) * 𝓕 (twistedSchwartzPhi r τ) (a * Real.exp u)

theorem typeIFirstFourierProfile_contDiff (r : ℕ) (τ a : ℝ) :
    ContDiff ℝ ∞ (typeIFirstFourierProfile r τ a) :=
  (((DICutoff.schwartzPhi r).smooth ⊤).comp ((contDiff_id.div_const 2).add contDiff_const)).mul
    (((𝓕 (twistedSchwartzPhi r τ)).smooth ⊤).comp (contDiff_const.mul Real.contDiff_exp))

theorem typeIFirstFourierProfile_support (r : ℕ) (τ a : ℝ) :
    Function.support (typeIFirstFourierProfile r τ a) ⊆ Icc (-3 : ℝ) 6 := by
  intro u hu
  have hp : DICutoff.phi r (u / 2 + 2) ≠ 0 := by
    intro hz
    exact hu (by simp only [typeIFirstFourierProfile, DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero, zero_mul])
  have hh := DICutoff.support_phi_subset r hp
  exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

theorem typeIFirstFourierProfile_hasCompactSupport (r : ℕ) (τ a : ℝ) :
    HasCompactSupport (typeIFirstFourierProfile r τ a) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (typeIFirstFourierProfile_support r τ a)

def typeIFirstFourierSchwartz (r : ℕ) (τ a : ℝ) : 𝓢(ℝ, ℂ) :=
  (typeIFirstFourierProfile_hasCompactSupport r τ a).toSchwartzMap (typeIFirstFourierProfile_contDiff r τ a)

@[simp] theorem typeIFirstFourierSchwartz_apply (r : ℕ) (τ a u : ℝ) :
    typeIFirstFourierSchwartz r τ a u = typeIFirstFourierProfile r τ a u := rfl

def typeIFirstMellinDensity (r : ℕ) (τ a t : ℝ) : ℂ := 𝓕 (typeIFirstFourierSchwartz r τ a) t

theorem typeIFirstMellinDensity_integrable (r : ℕ) (τ a : ℝ) :
    Integrable (typeIFirstMellinDensity r τ a) := (𝓕 (typeIFirstFourierSchwartz r τ a)).integrable

theorem typeIFirstFourierSchwartz_inversion (r : ℕ) (τ a u : ℝ) :
    typeIFirstFourierProfile r τ a u =
      ∫ t : ℝ, Complex.exp (((2 * Real.pi * (t * u) : ℝ) : ℂ) * Complex.I) * typeIFirstMellinDensity r τ a t := by
  have h := DFunLike.congr_fun
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) (typeIFirstFourierSchwartz r τ a)) u
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa only [RCLike.inner_apply, conj_trivial, smul_eq_mul, typeIFirstMellinDensity,
    typeIFirstFourierSchwartz_apply, mul_assoc, mul_comm, mul_left_comm] using h.symm

theorem typeIFirstMellinDensity_phase_integrable (r : ℕ) (τ a X R S : ℝ) :
    Integrable (fun t : ℝ ↦ geometricMellinPhase t X * geometricMellinPhase (-t) R *
      geometricMellinPhase (-t) S * typeIFirstMellinDensity r τ a t) := by
  apply (typeIFirstMellinDensity_integrable r τ a).norm.mono'
  · apply Continuous.aestronglyMeasurable
    unfold geometricMellinPhase typeIFirstMellinDensity
    fun_prop
  · exact Filter.Eventually.of_forall fun t ↦ by
      simp only [norm_mul, geometricMellinPhase_norm, one_mul, le_refl]

theorem typeIFirstFourier_mellin_inverse (r : ℕ) (τ a : ℝ) {X R S : ℝ}
    (hX : X ∈ Icc (1 : ℝ) 2) (hR : R ∈ Icc (1 : ℝ) 2) (hS : S ∈ Icc (1 : ℝ) 2) :
    𝓕 (twistedSchwartzPhi r τ) (a * X / (R * S)) =
      ∫ t : ℝ, geometricMellinPhase t X * geometricMellinPhase (-t) R *
        geometricMellinPhase (-t) S * typeIFirstMellinDensity r τ a t := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX.1
  have hR0 : 0 < R := zero_lt_one.trans_le hR.1
  have hS0 : 0 < S := zero_lt_one.trans_le hS.1
  have hlogs (Z : ℝ) (hZ : Z ∈ Icc (1 : ℝ) 2) : 0 ≤ Real.log Z ∧ Real.log Z ≤ 1 := by
    refine ⟨Real.log_nonneg hZ.1, ?_⟩
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hZ.1)).trans (by linarith only [hZ.2])
  have hlX := hlogs X hX
  have hlR := hlogs R hR
  have hlS := hlogs S hS
  let u := Real.log X - Real.log R - Real.log S
  have hp : DICutoff.phi r (u / 2 + 2) = 1 := DICutoff.phi_eq_one
    ⟨by dsimp only [u]; linarith only [hlX.1, hlR.2, hlS.2],
      by dsimp only [u]; linarith only [hlX.2, hlR.1, hlS.1]⟩
  have he : Real.exp u = X / (R * S) := by
    dsimp only [u]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hX0, Real.exp_log hR0, Real.exp_log hS0]
    ring
  have hphase (t : ℝ) : Complex.exp (((2 * Real.pi * (t * u) : ℝ) : ℂ) * Complex.I) =
      geometricMellinPhase t X * geometricMellinPhase (-t) R * geometricMellinPhase (-t) S := by
    unfold geometricMellinPhase
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [u]
    push_cast
    ring
  have hi := typeIFirstFourierSchwartz_inversion r τ a u
  rw [typeIFirstFourierProfile, DICutoff.schwartzPhi_apply, hp, Complex.ofReal_one, one_mul, he,
    ← mul_div_assoc] at hi
  simpa only [hphase] using hi

end

end Erdos287.PairPrimeMoment
