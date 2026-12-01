import Erdos287.SpectralProbe.SameSignRegularBound
import Erdos287.SpectralProbe.HolomorphicMatrixBound
import Erdos287.SpectralProbe.LevelMellinIdentity
import Erdos287.BesselTransform.ExceptionalContinuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

namespace Erdos287.SpectralProbe.ExchangeBudget

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma integrable_sameSignKernel_real {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (t : ℝ) :
    Integrable (fun u : ℝ => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u) := by
  by_cases ht : t = 0
  · subst t
    apply (g.integrable.norm.const_mul (Real.exp 200 * (1 + Real.log (2 * Y)))).mono'
      (by simpa using aestronglyMeasurable_sameSignKernel_zero g)
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp [hu]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa using norm_sameSignKernel_smallFrequency_support_le (Real.exp_pos u)
        (g.window u hu).2.2 hY (g.window u hu).1 (t := 0) (by norm_num)
  · exact integrable_sameSignKernel_nonzero g (Complex.ofReal_ne_zero.mpr ht)

lemma continuous_sameSignTransform_mellinTwist {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (t : ℝ) :
    Continuous (fun s : ℝ => sameSignTransform (g.mellinTwist s).physical (t : ℂ)) := by
  simp_rw [sameSignTransform_eq_logIntegral]
  apply continuous_of_dominated
    (bound := fun u : ℝ => ‖sameSignKernel (t : ℂ) (Real.exp u) * g.profile u‖)
  · intro s
    exact (integrable_sameSignKernel_real (g.mellinTwist s) hY t).aestronglyMeasurable
  · intro s
    apply Eventually.of_forall
    intro u
    simp only [LogTest.mellinTwist, norm_mul, logMellinPhase_norm, one_mul, le_refl]
  · exact (integrable_sameSignKernel_real g hY t).norm
  · apply Eventually.of_forall
    intro u
    dsimp [LogTest.mellinTwist, logMellinPhase]
    fun_prop

lemma measurable_sameSignRegularProfile_mellinTwist {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Measurable (fun s : ℝ => sameSignRegularProfile hN U (g.mellinTwist s) hY) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro r
  exact ((continuous_sameSignTransform_mellinTwist g hY
    (Real.sqrt (r.val - 1 / 4))).div_const _).measurable

lemma continuous_complexContinuousCalculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    Continuous (complexContinuousCalculus R hR) := by
  have hr : Continuous (continuousRealPart : C(spectrum ℝ R, ℂ) → C(spectrum ℝ R, ℝ)) :=
    ContinuousMap.continuous_postcomp ⟨Complex.re, Complex.continuous_re⟩
  have hi : Continuous (continuousImaginaryPart : C(spectrum ℝ R, ℂ) → C(spectrum ℝ R, ℝ)) :=
    ContinuousMap.continuous_postcomp ⟨Complex.im, Complex.continuous_im⟩
  exact ((cfcHom_continuous hR).comp hr).add (((cfcHom_continuous hR).comp hi).const_smul Complex.I)

lemma continuous_regularCoefficientVector {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℝ → ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (ha : ∀ n ∈ I, Continuous (fun s => a s n)) :
    Continuous (fun s => regularCoefficientVector hN U I (a s) hn0) := by
  unfold regularCoefficientVector subbandCoefficientVector bandCoefficientVector
  apply (surfaceSpectralProjection hN (Icc (1 / 4) U) measurableSet_Icc).continuous.comp
  exact continuous_finsetSum _ (fun n _ =>
    ((Complex.continuous_conj.comp (ha n n.property)).smul continuous_const))

def regularPairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  inner ℂ (regularCoefficientVector hN U I a hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (sameSignRegularProfile hN U g hY) (regularCoefficientVector hN U I b hn0))

lemma stronglyMeasurable_regularPairing_mellinTwist {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a b : ℝ → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0)
    (ha : ∀ n ∈ I, Continuous (fun s => a s n))
    (hb : ∀ n ∈ I, Continuous (fun s => b s n)) :
    StronglyMeasurable (fun s => regularPairing (g.mellinTwist s) hY hN U I (a s) (b s) hn0) := by
  have hp := (measurable_sameSignRegularProfile_mellinTwist hN U g hY).stronglyMeasurable
  have hc := (continuous_complexContinuousCalculus (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U)).comp_stronglyMeasurable hp
  have hv := (continuous_regularCoefficientVector hN U I a hn0 ha).stronglyMeasurable
  have hw := (continuous_regularCoefficientVector hN U I b hn0 hb).stronglyMeasurable
  exact hv.inner ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hc.prodMk hw))

lemma continuous_holomorphicTransform_mellinTwist {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    Continuous (fun s : ℝ => holomorphicTransform (g.mellinTwist s).physical k) := by
  simp_rw [holomorphicTransform_eq_logIntegral]
  apply continuous_of_dominated
    (bound := fun u : ℝ => ‖Complex.besselJ (k : ℂ) (Real.exp u) * g.profile u‖)
  · intro s
    exact (besselIntegral_integrable (g.mellinTwist s) (k : ℂ)).aestronglyMeasurable
  · intro s
    apply Eventually.of_forall
    intro u
    simp only [LogTest.mellinTwist, norm_mul, logMellinPhase_norm, one_mul, le_refl]
  · exact (besselIntegral_integrable g (k : ℂ)).norm
  · apply Eventually.of_forall
    intro u
    dsimp [LogTest.mellinTwist, logMellinPhase]
    fun_prop

lemma measurable_neumannHolomorphicSpectrum_mellinTwist {Y : ℝ} (g : LogTest Y)
    (N n m : ℕ) [NeZero N] :
    Measurable (fun s : ℝ => neumannHolomorphicSpectrum (g.mellinTwist s) N n m) := by
  unfold neumannHolomorphicSpectrum neumannPeterssonWeight
  exact Measurable.tsum (fun k =>
    (((continuous_holomorphicTransform_mellinTwist g (2 * k + 1)).const_mul _).mul_const _).measurable)

def holomorphicPairing {Y : ℝ} (g : LogTest Y) (N : ℕ) [NeZero N]
    (I : Finset ℤ) (a b : ℤ → ℂ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I, (b n * conj (a m)) * neumannHolomorphicSpectrum g N n.natAbs m.natAbs

lemma measurable_holomorphicPairing_mellinTwist {Y : ℝ} (g : LogTest Y)
    (N : ℕ) [NeZero N] (I : Finset ℤ) (a b : ℝ → ℤ → ℂ)
    (ha : ∀ n ∈ I, Continuous (fun s => a s n))
    (hb : ∀ n ∈ I, Continuous (fun s => b s n)) :
    Measurable (fun s : ℝ => holomorphicPairing (g.mellinTwist s) N I (a s) (b s)) := by
  unfold holomorphicPairing
  apply Finset.measurable_sum
  intro n hn
  apply Finset.measurable_sum
  intro m hm
  exact ((hb n hn).mul (Complex.continuous_conj.comp (ha m hm))).measurable.mul
    (measurable_neumannHolomorphicSpectrum_mellinTwist g N n.natAbs m.natAbs)

end
end Erdos287.SpectralProbe.ExchangeBudget
