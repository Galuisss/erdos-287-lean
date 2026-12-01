import Erdos287.SpectralProbe.Conjugation.ExceptionalMass
import Erdos287.SpectralProbe.ExceptionalEnvelope

namespace Erdos287.SpectralProbe.Conjugation

noncomputable section

open MeasureTheory MaassPoincare KuznetsovRadial
open MaassPoincare.Conjugation
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma spectralTwist_negate (a : ℤ → ℂ) (t : ℝ) :
    (fun n => star (spectralTwist a t (-n))) =
      spectralTwist (fun n => star (a (-n))) (-t) := by
  funext n
  change conj (spectralTwist a t (-n)) = spectralTwist (fun n => conj (a (-n))) (-t) n
  unfold spectralTwist
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.natAbs_neg, Complex.ofReal_neg]
  congr 2
  ring

lemma exceptionalRealMean_twist_negate (L U Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (t : ℝ) :
    exceptionalRealMean L U Y I (spectralTwist a t) hn0 =
      exceptionalRealMean L U Y (I.image (fun n => -n))
        (spectralTwist (fun n => star (a (-n))) (-t)) (negate_nonzero I hn0) := by
  rw [exceptionalRealMean_negate L U Y I (spectralTwist a t) hn0, spectralTwist_negate]

/-- The genuine eighteen-window twisted supremum is preserved under negative-frequency conjugation. -/
lemma exceptionalDyadicTwistSup_negate (C U Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalDyadicTwistSup C U Y I a hn0 =
      exceptionalDyadicTwistSup C U Y (I.image (fun n => -n))
        (fun n => star (a (-n))) (negate_nonzero I hn0) := by
  let f : Fin 18 × ℝ → ℝ := fun p =>
    exceptionalRealMean ((2 : ℝ) ^ p.1.val * C) U Y I (spectralTwist a p.2) hn0
  let g : Fin 18 × ℝ → ℝ := fun p =>
    exceptionalRealMean ((2 : ℝ) ^ p.1.val * C) U Y (I.image (fun n => -n))
      (spectralTwist (fun n => star (a (-n))) p.2) (negate_nonzero I hn0)
  let flip : Fin 18 × ℝ → Fin 18 × ℝ := fun p => (p.1, -p.2)
  have he : f = g ∘ flip := by
    funext p
    exact exceptionalRealMean_twist_negate ((2 : ℝ) ^ p.1.val * C) U Y I a hn0 p.2
  have hs : Function.Surjective flip := by
    intro p
    exact ⟨(p.1, -p.2), by simp [flip]⟩
  change sSup (Set.range f) = sSup (Set.range g)
  exact congrArg (fun S : Set ℝ => sSup S)
    ((congrArg Set.range he).trans (hs.range_comp g))

end

end Erdos287.SpectralProbe.Conjugation
