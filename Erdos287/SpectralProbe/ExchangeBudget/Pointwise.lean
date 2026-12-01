import Erdos287.SpectralProbe.ExchangeBudget.Measurable

namespace Erdos287.SpectralProbe.ExchangeBudget

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def coefficientMass (I : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2

lemma coefficientMass_nonneg (I : Finset ℤ) (a : ℤ → ℂ) : 0 ≤ coefficientMass I a := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma coefficientMass_twist (I : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    coefficientMass I (spectralTwist a t) = coefficientMass I a := spectralTwist_mass I a t

lemma coefficientMass_conj (I : Finset ℤ) (a : ℤ → ℂ) :
    coefficientMass I (fun n => conj (a n)) = coefficientMass I a := by
  simp only [coefficientMass, Complex.norm_conj]

lemma norm_regularPairing_le {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a b : ℤ → ℂ) {P A : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hA : 0 ≤ A) (ha : coefficientMass I a = A) (hb : coefficientMass I b = A) :
    ‖regularPairing g hY hN U I a b hn0‖ ≤
      Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / N) * A := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hD := derivativeBudget_nonneg g
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hs := same_sign_regular_bilinear_bound hN U g hY I I a b hP hP hn0 hn0 hnP hnP
  change ‖regularPairing g hY hN U I a b hn0‖ ^ 2 ≤ _ at hs
  change _ ≤ _ ^ 2 * ((1 + P / N) * coefficientMass I a) *
    ((1 + P / N) * coefficientMass I b) at hs
  rw [ha, hb] at hs
  have he : Real.exp 301200 = Real.exp 200 * Real.exp 301000 := by
    rw [← Real.exp_add]
    norm_num
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  convert hs using 1
  rw [he]
  ring

lemma natAbs_cast_of_pos {n : ℤ} (hn : 0 < n) : (n.natAbs : ℤ) = n := by
  rw [Int.natCast_natAbs, abs_of_pos hn]

lemma sum_natAbs_image (I : Finset ℤ) (hn : ∀ n ∈ I, 0 < n) (F : ℕ → ℂ) :
    (∑ n ∈ I.image Int.natAbs, F n) = ∑ n ∈ I, F n.natAbs := by
  classical
  apply Finset.sum_image
  intro n hnI m hmI hnm
  calc
    n = (n.natAbs : ℤ) := (natAbs_cast_of_pos (hn n hnI)).symm
    _ = (m.natAbs : ℤ) := congrArg Nat.cast hnm
    _ = m := natAbs_cast_of_pos (hn m hmI)

lemma sum_natAbs_image_real (I : Finset ℤ) (hn : ∀ n ∈ I, 0 < n) (F : ℕ → ℝ) :
    (∑ n ∈ I.image Int.natAbs, F n) = ∑ n ∈ I, F n.natAbs := by
  classical
  apply Finset.sum_image
  intro n hnI m hmI hnm
  calc
    n = (n.natAbs : ℤ) := (natAbs_cast_of_pos (hn n hnI)).symm
    _ = (m.natAbs : ℤ) := congrArg Nat.cast hnm
    _ = m := natAbs_cast_of_pos (hn m hmI)

lemma norm_holomorphicPairing_le {Y : ℝ} (g : LogTest Y) (N : ℕ) [NeZero N]
    (I : Finset ℤ) (a b : ℤ → ℂ) {P A : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hA : 0 ≤ A) (ha : coefficientMass I a = A) (hb : coefficientMass I b = A) :
    ‖holomorphicPairing g N I a b‖ ≤ 400 * derivativeBudget g * (1 + P / N) * A := by
  classical
  let J := I.image Int.natAbs
  have hJ (n : ℕ) (hnJ : n ∈ J) : ∃ m ∈ I, m.natAbs = n := Finset.mem_image.mp hnJ
  have hJn : ∀ n ∈ J, 0 < n := by
    intro n hnJ
    obtain ⟨m, hm, rfl⟩ := hJ n hnJ
    exact Int.natAbs_pos.mpr (hn m hm).ne'
  have hJP : ∀ n ∈ J, (n : ℝ) ≤ 2 * P := by
    intro n hnJ
    obtain ⟨m, hm, rfl⟩ := hJ n hnJ
    exact hnP m hm
  have he : holomorphicPairing g N I a b =
      ∑ n ∈ J, ∑ m ∈ J, (b (n : ℤ) * conj (a (m : ℤ))) * neumannHolomorphicSpectrum g N n m := by
    dsimp only [J, holomorphicPairing]
    simp_rw [sum_natAbs_image I hn]
    apply Finset.sum_congr rfl
    intro n hnI
    apply Finset.sum_congr rfl
    intro m hmI
    rw [natAbs_cast_of_pos (hn n hnI), natAbs_cast_of_pos (hn m hmI)]
  have hm (c : ℤ → ℂ) : (∑ n ∈ J, ‖c (n : ℤ)‖ ^ 2) = coefficientMass I c := by
    rw [sum_natAbs_image_real I hn]
    apply Finset.sum_congr rfl
    intro n hnI
    rw [natAbs_cast_of_pos (hn n hnI)]
  rw [he]
  have hs := neumannHolomorphicSpectrum_bilinear_bound (N := N) g J
    (fun n => b (n : ℤ)) (fun n => a (n : ℤ)) hP hJn hJP
  rw [hm b, hm a, hb, ha] at hs
  convert hs using 1
  rw [mul_assoc (400 * derivativeBudget g * (1 + P / N)), Real.mul_self_sqrt hA]

def spectralError {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  exact regularPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 +
    holomorphicPairing g (N : ℕ) I a b

lemma norm_spectralError_le {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) {P A : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hA : 0 ≤ A) (ha : coefficientMass I a = A) (hb : coefficientMass I b = A) :
    ‖spectralError g hY N U I a b (fun n hnI => (hn n hnI).ne')‖ ≤
      2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / (N : ℕ)) * A := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  have hN0 : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have hl : 1 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have he : (400 : ℝ) ≤ Real.exp 301200 := by linarith [Real.add_one_le_exp (301200 : ℝ)]
  have hh := norm_holomorphicPairing_le g (N : ℕ) I a b hP hn hnP hA ha hb
  have hr := norm_regularPairing_le g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n))
    hP (fun n hnI => (hn n hnI).ne') hnP hA
    ((coefficientMass_conj I a).trans ha) ((coefficientMass_conj I b).trans hb)
  have hD := derivativeBudget_nonneg g
  change ‖regularPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) _ +
    holomorphicPairing g (N : ℕ) I a b‖ ≤ _
  apply (norm_add_le _ _).trans
  apply (add_le_add hr hh).trans
  have hb : 400 * derivativeBudget g * (1 + P / (N : ℕ)) * A ≤
      Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / (N : ℕ)) * A := by
    gcongr
    exact he.trans (le_mul_of_one_le_right (Real.exp_pos _).le hl)
  linarith

end
end Erdos287.SpectralProbe.ExchangeBudget
