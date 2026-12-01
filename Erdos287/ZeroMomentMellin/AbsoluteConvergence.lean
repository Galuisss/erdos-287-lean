import Erdos287.BFMCoefficients.MellinCoefficients
import Erdos287.PreSieve.CRT
import Mathlib.Analysis.PSeries

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter
open BFMCoefficients

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def gcdCoordinates (x : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (Nat.gcd x.1 x.2, x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2)

theorem gcdCoordinates_injective : Function.Injective gcdCoordinates := by
  intro x y hxy
  have hg := congrArg Prod.fst hxy
  have ha := congrArg (fun z : ℕ × (ℕ × ℕ) ↦ z.2.1) hxy
  have hb := congrArg (fun z : ℕ × (ℕ × ℕ) ↦ z.2.2) hxy
  dsimp [gcdCoordinates] at hg ha hb
  apply Prod.ext
  · calc
      x.1 = (x.1 / Nat.gcd x.1 x.2) * Nat.gcd x.1 x.2 := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = (y.1 / Nat.gcd y.1 y.2) * Nat.gcd y.1 y.2 := by rw [ha, hg]
      _ = y.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  · calc
      x.2 = (x.2 / Nat.gcd x.1 x.2) * Nat.gcd x.1 x.2 := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      _ = (y.2 / Nat.gcd y.1 y.2) * Nat.gcd y.1 y.2 := by rw [hb, hg]
      _ = y.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

/-- Three convergent p-series dominate the complete two-divisor Dirichlet kernel. -/
def pairMajorant (ε : ℝ) (x : ℕ × ℕ) : ℝ :=
  (Nat.gcd x.1 x.2 : ℝ) ^ (-1 - 2 * ε) *
    ((x.1 / Nat.gcd x.1 x.2 : ℕ) : ℝ) ^ (-1 - ε) *
    ((x.2 / Nat.gcd x.1 x.2 : ℕ) : ℝ) ^ (-1 - ε)

theorem pairMajorant_nonneg (ε : ℝ) (x : ℕ × ℕ) : 0 ≤ pairMajorant ε x := by
  unfold pairMajorant
  positivity

theorem pairMajorant_summable {ε : ℝ} (hε : 0 < ε) : Summable (pairMajorant ε) := by
  have hg : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 - 2 * ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have ha : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 - ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hab : Summable (fun z : ℕ × ℕ ↦ (z.1 : ℝ) ^ (-1 - ε) * (z.2 : ℝ) ^ (-1 - ε)) :=
    ha.mul_of_nonneg ha (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hall : Summable (fun z : ℕ × (ℕ × ℕ) ↦ (z.1 : ℝ) ^ (-1 - 2 * ε) *
      ((z.2.1 : ℝ) ^ (-1 - ε) * (z.2.2 : ℝ) ^ (-1 - ε))) :=
    hg.mul_of_nonneg hab (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  unfold pairMajorant
  simpa only [Function.comp_def, gcdCoordinates, mul_assoc] using hall.comp_injective gcdCoordinates_injective

theorem pairMajorant_eq {ε : ℝ} {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    pairMajorant ε (d, e) =
      (d : ℝ) ^ (-ε) * (e : ℝ) ^ (-ε) / (Nat.lcm d e : ℝ) := by
  let g := Nat.gcd d e
  let a := d / g
  let b := e / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hda : a * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have heb : b * g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have ha : 0 < a := by nlinarith
  have hb : 0 < b := by nlinarith
  have hl : Nat.lcm d e = g * a * b := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * Nat.lcm d e = d * e := Nat.gcd_mul_lcm d e
      _ = g * (g * a * b) := by rw [← hda, ← heb]; ring
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hgp : (g : ℝ) ^ (-1 - 2 * ε) =
      ((g : ℝ) ^ (-ε) * (g : ℝ) ^ (-ε)) / g := by
    rw [show -1 - 2 * ε = (-ε + -ε) - 1 by ring,
      Real.rpow_sub hgR, Real.rpow_add hgR, Real.rpow_one]
  have hap : (a : ℝ) ^ (-1 - ε) = (a : ℝ) ^ (-ε) / a := by
    rw [show -1 - ε = -ε - 1 by ring, Real.rpow_sub haR, Real.rpow_one]
  have hbp : (b : ℝ) ^ (-1 - ε) = (b : ℝ) ^ (-ε) / b := by
    rw [show -1 - ε = -ε - 1 by ring, Real.rpow_sub hbR, Real.rpow_one]
  change (g : ℝ) ^ (-1 - 2 * ε) * (a : ℝ) ^ (-1 - ε) * (b : ℝ) ^ (-1 - ε) = _
  rw [hgp, hap, hbp, hl, ← hda, ← heb]
  push_cast
  rw [Real.mul_rpow haR.le hgR.le, Real.mul_rpow hbR.le hgR.le]
  field_simp

def tuplePairMajorant (k : ℕ) (ε : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) : ℝ :=
  ∏ i, pairMajorant ε (x.1 i, x.2 i)

theorem tuplePairMajorant_nonneg (k : ℕ) (ε : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    0 ≤ tuplePairMajorant k ε x :=
  Finset.prod_nonneg fun _ _ ↦ pairMajorant_nonneg ε _

theorem tuplePairMajorant_summable (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (tuplePairMajorant k ε) := by
  have hcount : Measure.pi (fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) = Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    simp
  have hi : Integrable (pairMajorant ε) Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pairMajorant_nonneg ε _)] using pairMajorant_summable hε
  have hprod := Integrable.fintype_prod (μ := fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) (fun _ ↦ hi)
  rw [hcount] at hprod
  have hs : Summable (fun x : Fin k → ℕ × ℕ ↦ ∏ i, pairMajorant ε (x i)) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pairMajorant_nonneg ε _)]
      using integrable_count_iff.mp hprod
  let F : ((Fin k → ℕ) × (Fin k → ℕ)) → Fin k → ℕ × ℕ := fun x i ↦ (x.1 i, x.2 i)
  have hF : Function.Injective F := by
    intro x y hxy
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (congrFun hxy i)
    · funext i
      exact congrArg Prod.snd (congrFun hxy i)
  exact hs.comp_injective hF

def coordinateDirichletTerm (N : ℝ) (d e : ℕ) (s s' : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℂ) * mellinExponential (Real.log d / Real.log N) s) *
    ((ArithmeticFunction.moebius e : ℂ) * mellinExponential (Real.log e / Real.log N) s') /
      (Nat.lcm d e : ℂ)

theorem coordinateDirichletTerm_norm_le {N : ℝ} (_hN : 1 < N) (d e : ℕ) (s s' : ℝ) :
    ‖coordinateDirichletTerm N d e s s'‖ ≤ pairMajorant (Real.log N)⁻¹ (d, e) := by
  by_cases hd : d = 0
  · subst d
    simpa [coordinateDirichletTerm] using pairMajorant_nonneg (Real.log N)⁻¹ (0, e)
  by_cases he : e = 0
  · subst e
    simpa [coordinateDirichletTerm] using pairMajorant_nonneg (Real.log N)⁻¹ (d, 0)
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  have hepos : 0 < e := Nat.pos_of_ne_zero he
  have hnorm (n : ℕ) (hn : 0 < n) (u : ℝ) :
      ‖mellinExponential (Real.log n / Real.log N) u‖ = (n : ℝ) ^ (-(Real.log N)⁻¹) := by
    rw [mellinExponential_norm, Real.rpow_def_of_pos (by exact_mod_cast hn)]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  have hmu (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_intCast, Int.norm_eq_abs] using
      (show (|ArithmeticFunction.moebius n| : ℝ) ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))
  rw [pairMajorant_eq hdpos hepos, coordinateDirichletTerm, norm_div, norm_mul,
    norm_mul, norm_mul, hnorm d hdpos, hnorm e hepos, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul
  · exact mul_le_of_le_one_left (by positivity) (hmu d)
  · exact mul_le_of_le_one_left (by positivity) (hmu e)
  · positivity
  · positivity

theorem coordinateDirichletTerm_summable {N : ℝ} (hN : 1 < N) (s s' : ℝ) :
    Summable (fun x : ℕ × ℕ ↦ ‖coordinateDirichletTerm N x.1 x.2 s s'‖) :=
  (pairMajorant_summable (inv_pos.mpr (Real.log_pos hN))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun _ ↦ coordinateDirichletTerm_norm_le hN _ _ s s')

theorem tupleDirichletTerm_summable (k : ℕ) {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    Summable (fun x : (Fin k → ℕ) × (Fin k → ℕ) ↦
      ‖∏ i, coordinateDirichletTerm N (x.1 i) (x.2 i) (s i) (s' i)‖) := by
  apply (tuplePairMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _)
  intro x
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ coordinateDirichletTerm_norm_le hN _ _ _ _)

def crtDirichletTerm {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) (s s' : Fin k → ℝ) : ℂ :=
  (A.divisorPairDensity U x.1 x.2 : ℂ) * divisorMellinFactor N x.1 s * divisorMellinFactor N x.2 s'

theorem crtDirichletTerm_eq {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) (s s' : Fin k → ℝ) :
    crtDirichletTerm A U N x s s' =
      if MaynardSieve.CoprimeModuli (preSieveModulus U A.modulus) (fun i ↦ Nat.lcm (x.1 i) (x.2 i)) ∧
          ∀ i, (A.primeSlopes i).Coprime (Nat.lcm (x.1 i) (x.2 i)) then
        (preSieveModulus U A.modulus : ℂ)⁻¹ *
          ∏ i, coordinateDirichletTerm N (x.1 i) (x.2 i) (s i) (s' i) else 0 := by
  unfold crtDirichletTerm IntegerTemplate.divisorPairDensity
  dsimp only
  split_ifs
  · simp only [divisorMellinFactor, coordinateDirichletTerm,
      Finset.prod_mul_distrib,
      Nat.cast_mul, Nat.cast_prod, div_eq_mul_inv, mul_inv_rev]
    push_cast
    simp only [Finset.prod_inv_distrib]
    ring
  · simp

theorem crtDirichletTerm_norm_le {k : ℕ} (A : IntegerTemplate k) (U : ℕ) {N : ℝ}
    (hN : 1 < N) (x : (Fin k → ℕ) × (Fin k → ℕ)) (s s' : Fin k → ℝ) :
    ‖crtDirichletTerm A U N x s s'‖ ≤
      (preSieveModulus U A.modulus : ℝ)⁻¹ * tuplePairMajorant k (Real.log N)⁻¹ x := by
  rw [crtDirichletTerm_eq]
  split_ifs
  · rw [norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun _ _ ↦ coordinateDirichletTerm_norm_le hN _ _ _ _)
  · simp only [norm_zero]
    exact mul_nonneg (by positivity) (tuplePairMajorant_nonneg _ _ _)

theorem crtDirichletTerm_norm_summable {k : ℕ} (A : IntegerTemplate k) (U : ℕ) {N : ℝ}
    (hN : 1 < N) (s s' : Fin k → ℝ) :
    Summable (fun x : (Fin k → ℕ) × (Fin k → ℕ) ↦ ‖crtDirichletTerm A U N x s s'‖) :=
  ((tuplePairMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).mul_left
    (preSieveModulus U A.modulus : ℝ)⁻¹).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun x ↦ crtDirichletTerm_norm_le A U hN x s s')

end

end Erdos287.ZeroMomentMellin
