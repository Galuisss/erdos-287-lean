import Erdos287.MaassPoincare.Conjugation.Band
import Erdos287.SpectralProbe.BandCoefficient

namespace Erdos287.SpectralProbe.Conjugation

noncomputable section

open MeasureTheory MaassPoincare KuznetsovRadial
open MaassPoincare.Conjugation
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma negate_nonzero (I : Finset ℤ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ∀ n ∈ I.image (fun n => -n), n ≠ 0 := by
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  exact neg_ne_zero.mpr (hn0 m hm)

/-- The concrete bijection from a finite frequency carrier to its negative. -/
def negateIndexEquiv (I : Finset ℤ) : I ≃ I.image (fun n => -n) where
  toFun n := ⟨-n.val, Finset.mem_image.mpr ⟨n.val, n.property, rfl⟩⟩
  invFun n := ⟨-n.val, by
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp n.property
    rw [← he, neg_neg]
    exact hm⟩
  left_inv n := Subtype.ext (neg_neg n.val)
  right_inv n := Subtype.ext (neg_neg n.val)

/-- Finite actual Fourier synthesis commutes with negative-frequency conjugation. -/
lemma bandCoefficientVector_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    bandCoefficientVector hN T (I.image (fun n => -n)) (fun n => conj (a (-n)))
      (negate_nonzero I hn0) = conjugate (bandCoefficientVector hN T I a hn0) := by
  unfold bandCoefficientVector
  change (∑ n : I.image (fun n => -n), conj (a (-n.val)) •
      bandRadialCoefficient hN T n.val _) =
    antiunitary (∑ n : I, a n.val • bandRadialCoefficient hN T n.val _)
  rw [map_sum]
  symm
  apply Fintype.sum_equiv (negateIndexEquiv I)
  intro n
  change conjugate (a n.val • bandRadialCoefficient hN T n.val _) =
    conj (a (-(-n.val))) • bandRadialCoefficient hN T (-n.val) _
  rw [conjugate_smul, bandRadialCoefficient_conjugate hN T n.val (hn0 n.val n.property), neg_neg]

lemma sum_norm_sq_negate (I : Finset ℤ) (a : ℤ → ℂ) :
    (∑ n ∈ I.image (fun n => -n), ‖conj (a (-n))‖ ^ 2) = ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [Finset.sum_image (fun n hn m hm he => neg_injective he)]
  simp only [neg_neg, Complex.norm_conj]

lemma negate_natAbs_bound (I : Finset ℤ) {P : ℝ}
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ∀ n ∈ I.image (fun n => -n), (n.natAbs : ℝ) ≤ 2 * P := by
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  simpa only [Int.natAbs_neg] using hnP m hm

end

end Erdos287.SpectralProbe.Conjugation
