import Erdos287.DIBilinear.SameSignBand
import Erdos287.SpectralProbe.CoefficientFilters

/-! Natural positive Fourier carriers and their original integer-indexed surface columns. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def natCarrier (I : Finset ℕ) : Finset ℤ := I.image Int.ofNat

def natCoefficient (a : ℕ → ℂ) (n : ℤ) : ℂ := a n.toNat

lemma natCarrier_nonzero (I : Finset ℕ) (hn : ∀ n ∈ I, 0 < n) :
    ∀ n ∈ natCarrier I, n ≠ 0 := by
  intro n hnI
  rcases Finset.mem_image.mp hnI with ⟨m, hm, rfl⟩
  change (m : ℤ) ≠ 0
  exact_mod_cast (hn m hm).ne'

lemma natCarrier_length (I : Finset ℕ) {P : ℝ} (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ∀ n ∈ natCarrier I, (n.natAbs : ℝ) ≤ 2 * P := by
  intro n hnI
  rcases Finset.mem_image.mp hnI with ⟨m, hm, rfl⟩
  change ((m : ℤ).natAbs : ℝ) ≤ 2 * P
  simpa only [Int.natAbs_natCast] using hnP m hm

lemma natCarrier_sum {A : Type*} [AddCommMonoid A] (I : Finset ℕ) (f : ℤ → A) :
    ∑ n ∈ natCarrier I, f n = ∑ n ∈ I, f (n : ℤ) := by
  apply Finset.sum_image
  intro a ha b hb hab
  exact Int.ofNat_inj.mp hab

lemma natCoefficient_energy (I : Finset ℕ) (a : ℕ → ℂ) :
    ∑ n ∈ natCarrier I, ‖natCoefficient a n‖ ^ 2 = ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [natCarrier_sum]
  simp only [natCoefficient, Int.toNat_natCast]

def natBandColumn {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℕ) (a : ℕ → ℂ) :
    Lp ℂ 2 (quotientArea N) := ∑ n ∈ I, a n • bandCoefficientAt hN U (n : ℤ)

lemma natBandColumn_eq {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℕ) (a : ℕ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) :
    natBandColumn hN U I a = bandCoefficientVector hN U (natCarrier I) (natCoefficient a)
      (natCarrier_nonzero I hn) := by
  rw [bandCoefficientVector_eq_sum, natCarrier_sum]
  simp only [natCoefficient, Int.toNat_natCast, natBandColumn]

lemma natBandColumn_eq_radial_sum {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℕ) (a : ℕ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) :
    natBandColumn hN U I a = ∑ n : I, a n • bandRadialCoefficient hN U (n : ℤ)
      (by exact_mod_cast (hn n n.property).ne') := by
  unfold natBandColumn
  rw [← Finset.sum_coe_sort I]
  apply Finset.sum_congr rfl
  intro n hnI
  rw [bandCoefficientAt, dif_pos (by exact_mod_cast (hn n n.property).ne' : (n : ℤ) ≠ 0)]

lemma bandRadialCoefficient_scalar_support_of_gap {N : ℕ} (hN : 0 < N) (U : ℝ)
    (n : ℤ) (hn : n ≠ 0)
    (hgap : surfaceSpectralProjection hN (Ioo 0 SingleExchange.lowerExceptionalEdge) measurableSet_Ioo
      (bandRadialCoefficient hN U n hn) = 0) :
    ∀ᵐ r : spectrum ℝ (bandLaplacian hN U) ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandRadialCoefficient hN U n hn),
      r.val ∈ Icc SingleExchange.lowerExceptionalEdge U := by
  have hnI : ∀ m ∈ ({n} : Finset ℤ), m ≠ 0 := by simpa only [Finset.mem_singleton] using (fun m h => h ▸ hn)
  have hgapI : SingleExchange.RadialGap hN U {n} hnI := by
    intro m hm
    rcases Finset.mem_singleton.mp hm with rfl
    exact hgap
  simpa only [bandCoefficientVector_singleton hN U n hn hnI, one_smul] using
    SingleExchange.bandCoefficientVector_scalar_support hN U {n} (fun _ => 1) hnI hgapI

end
end Erdos287.DIBilinear
