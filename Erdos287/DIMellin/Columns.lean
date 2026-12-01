import Erdos287.DIMellin.Source
import Erdos287.DIBilinear.NatColumns
import Erdos287.DIBilinear.DyadicCauchy

/-! The genuine two unit Mellin columns and their unchanged finite energies. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def frequencyWindow (P : ℝ) : Finset ℕ := naturalDyadicWindow P

lemma frequencyWindow_pos {P : ℝ} {n : ℕ} (hn : n ∈ frequencyWindow P) : 0 < n :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1

lemma frequencyWindow_bounds {P : ℝ} (hP : 0 ≤ P) {n : ℕ} (hn : n ∈ frequencyWindow P) :
    P ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * P := naturalDyadicWindow_mem hP hn

lemma frequencyWindow_card {P : ℝ} (hP : 0 ≤ P) : ((frequencyWindow P).card : ℝ) ≤ 2 * P :=
  naturalDyadicWindow_card hP

def negativeFrequencyWindow (P : ℝ) : Finset ℤ := (frequencyWindow P).image (fun n : ℕ => -(n : ℤ))

lemma negativeFrequencyWindow_neg {P : ℝ} {n : ℤ} (hn : n ∈ negativeFrequencyWindow P) : n < 0 := by
  rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
  exact neg_neg_of_pos (by exact_mod_cast frequencyWindow_pos hm)

lemma negativeFrequencyWindow_bounds {P : ℝ} (hP : 0 ≤ P) {n : ℤ} (hn : n ∈ negativeFrequencyWindow P) :
    P ≤ (n.natAbs : ℝ) ∧ (n.natAbs : ℝ) ≤ 2 * P := by
  rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
  simpa only [Int.natAbs_neg, Int.natAbs_natCast] using frequencyWindow_bounds hP hm

lemma negativeFrequencyWindow_card {P : ℝ} (hP : 0 ≤ P) : ((negativeFrequencyWindow P).card : ℝ) ≤ 2 * P :=
  (Nat.cast_le.mpr (Finset.card_image_le)).trans (frequencyWindow_card hP)

def hColumnNat (P : ℝ) (ξ : ℂ) (n : ℕ) : ℂ := geometricMellinPhase ξ.im ((n : ℝ) / P)

def hColumnInt (P : ℝ) (ξ : ℂ) (n : ℤ) : ℂ := geometricMellinPhase ξ.im ((n.natAbs : ℝ) / P)

def bColumnNat {ι : Type*} (Q : ℝ) (B : ι → ℕ → ℂ) (ξ : ℂ) (q : ι) (n : ℕ) : ℂ :=
  B q n * geometricMellinPhase (-ξ.im) ((n : ℝ) / Q)

lemma hColumnNat_norm (P : ℝ) (ξ : ℂ) (n : ℕ) : ‖hColumnNat P ξ n‖ = 1 := geometricMellinPhase_norm _ _

lemma hColumnInt_norm (P : ℝ) (ξ : ℂ) (n : ℤ) : ‖hColumnInt P ξ n‖ = 1 := geometricMellinPhase_norm _ _

lemma bColumnNat_norm {ι : Type*} (Q : ℝ) (B : ι → ℕ → ℂ) (ξ : ℂ) (q : ι) (n : ℕ) :
    ‖bColumnNat Q B ξ q n‖ = ‖B q n‖ := by
  simp only [bColumnNat, norm_mul, geometricMellinPhase_norm, mul_one]

lemma hColumnNat_energy (P : ℝ) (ξ : ℂ) (I : Finset ℕ) :
    (∑ n ∈ I, ‖hColumnNat P ξ n‖ ^ 2) = (I.card : ℝ) := by simp only [hColumnNat_norm, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma hColumnInt_energy (P : ℝ) (ξ : ℂ) (I : Finset ℤ) :
    (∑ n ∈ I, ‖hColumnInt P ξ n‖ ^ 2) = (I.card : ℝ) := by simp only [hColumnInt_norm, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma bColumnNat_energy {ι : Type*} (Q : ℝ) (B : ι → ℕ → ℂ) (ξ : ℂ) (q : ι) (J : Finset ℕ) :
    (∑ n ∈ J, ‖bColumnNat Q B ξ q n‖ ^ 2) = ∑ n ∈ J, ‖B q n‖ ^ 2 := by simp only [bColumnNat_norm]

lemma continuous_hColumnNat (P : ℝ) (n : ℕ) : Continuous (fun ξ : ℂ => hColumnNat P ξ n) := by
  unfold hColumnNat geometricMellinPhase
  fun_prop

lemma continuous_hColumnInt (P : ℝ) (n : ℤ) : Continuous (fun ξ : ℂ => hColumnInt P ξ n) := by
  unfold hColumnInt geometricMellinPhase
  fun_prop

lemma continuous_bColumnNat {ι : Type*} (Q : ℝ) (B : ι → ℕ → ℂ) (q : ι) (n : ℕ) :
    Continuous (fun ξ : ℂ => bColumnNat Q B ξ q n) := by
  unfold bColumnNat geometricMellinPhase
  fun_prop

end
end Erdos287.DIMellin
