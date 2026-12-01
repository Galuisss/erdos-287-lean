import Erdos287.SinglePrimeMoment.TotientSeries
import Erdos287.SinglePrimeMoment.EulerProduct

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory BFMCoefficients ZeroMomentMellin MaynardSieve

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def pairTotientMajorant (ε : ℝ) (x : ℕ × ℕ) : ℝ :=
  totientSeries (2 * ε) (Nat.gcd x.1 x.2) *
    totientSeries ε (x.1 / Nat.gcd x.1 x.2) * totientSeries ε (x.2 / Nat.gcd x.1 x.2)

theorem pairTotientMajorant_nonneg (ε : ℝ) (x : ℕ × ℕ) : 0 ≤ pairTotientMajorant ε x := by
  unfold pairTotientMajorant
  exact mul_nonneg (mul_nonneg (totientSeries_nonneg _ _) (totientSeries_nonneg _ _)) (totientSeries_nonneg _ _)

theorem pairTotientMajorant_summable {ε : ℝ} (hε : 0 < ε) : Summable (pairTotientMajorant ε) := by
  have ha := totientSeries_summable hε
  have hg := totientSeries_summable (show 0 < 2 * ε by positivity)
  have hab := ha.mul_of_nonneg ha (totientSeries_nonneg ε) (totientSeries_nonneg ε)
  have hall := hg.mul_of_nonneg hab (totientSeries_nonneg _) (fun _ ↦ mul_nonneg (totientSeries_nonneg _ _) (totientSeries_nonneg _ _))
  unfold pairTotientMajorant
  simpa only [Function.comp_def, gcdCoordinates, mul_assoc] using
    hall.comp_injective gcdCoordinates_injective

theorem pairTotientMajorant_bound {ε : ℝ} {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    (d : ℝ) ^ (-ε) * (e : ℝ) ^ (-ε) / ((Nat.lcm d e).totient : ℝ) ≤ pairTotientMajorant ε (d, e) := by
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
  have hφg : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  have hφa : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
  have hφb : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  have hφ : (g.totient : ℝ) * a.totient * b.totient ≤ (Nat.lcm d e).totient := by
    exact_mod_cast (show g.totient * a.totient * b.totient ≤ (Nat.lcm d e).totient by
      rw [hl]
      exact (Nat.mul_le_mul_right _ (Nat.totient_super_multiplicative g a)).trans
        (Nat.totient_super_multiplicative (g * a) b))
  have hfrac := div_le_div_of_nonneg_left (show 0 ≤ (d : ℝ) ^ (-ε) * (e : ℝ) ^ (-ε) by positivity)
    (mul_pos (mul_pos hφg hφa) hφb) hφ
  apply hfrac.trans_eq
  change _ = totientSeries (2 * ε) g * totientSeries ε a * totientSeries ε b
  unfold totientSeries
  rw [← hda, ← heb]
  push_cast
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ a) (by positivity : (0 : ℝ) ≤ g),
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ b) (by positivity : (0 : ℝ) ≤ g)]
  rw [show -(2 * ε) = -ε + -ε by ring, Real.rpow_add (by exact_mod_cast hg)]
  ring

theorem pairTotientMajorant_tsum_bound {v : ℝ} (hv : 0 < v) :
    (∑' x : ℕ × ℕ, pairTotientMajorant v⁻¹ x) ≤ (v + 2) ^ 6 := by
  let ε := v⁻¹
  have hε : 0 < ε := inv_pos.mpr hv
  have hf := totientSeries_summable hε
  have hg := totientSeries_summable (show 0 < 2 * ε by positivity)
  have hff := hf.mul_of_nonneg hf (totientSeries_nonneg _) (totientSeries_nonneg _)
  have hall := hg.mul_of_nonneg hff (totientSeries_nonneg _)
    (fun _ ↦ mul_nonneg (totientSeries_nonneg _ _) (totientSeries_nonneg _ _))
  have ht := tsum_comp_le_tsum_of_inj hall (fun _ ↦ mul_nonneg (totientSeries_nonneg _ _)
    (mul_nonneg (totientSeries_nonneg _ _) (totientSeries_nonneg _ _))) gcdCoordinates_injective
  have hgs : (∑' n, totientSeries (2 * ε) n) ≤ (v + 2) ^ 2 := by
    apply (totientSeries_tsum_bound (show 0 < 2 * ε by positivity)).trans
    dsimp [ε]
    rw [mul_inv_rev, inv_inv]
    nlinarith [sq_nonneg v]
  have hfs : (∑' n, totientSeries ε n) ≤ (v + 2) ^ 2 := by simpa [ε, add_comm] using totientSeries_tsum_bound hε
  calc
    _ ≤ (∑' n, totientSeries (2 * ε) n) * ((∑' n, totientSeries ε n) * ∑' n, totientSeries ε n) := by
      rw [hf.tsum_mul_tsum hf hff, hg.tsum_mul_tsum hff hall]
      simpa only [Function.comp_def, gcdCoordinates, pairTotientMajorant, mul_assoc, ε] using ht
    _ ≤ (v + 2) ^ 2 * ((v + 2) ^ 2 * (v + 2) ^ 2) := by
      have hf0 : 0 ≤ ∑' n, totientSeries ε n := tsum_nonneg (totientSeries_nonneg _)
      exact mul_le_mul hgs (mul_le_mul hfs hfs hf0 (by positivity)) (mul_nonneg hf0 hf0) (by positivity)
    _ = _ := by ring

def coordinateTotientTerm (N : ℝ) (d e : ℕ) (s t : ℝ) : ℂ :=
  oneDivisorFactor N d s * oneDivisorFactor N e t / ((Nat.lcm d e).totient : ℂ)

theorem coordinateTotientTerm_norm_le {N : ℝ} (_hN : 1 < N) (d e : ℕ) (s t : ℝ) :
    ‖coordinateTotientTerm N d e s t‖ ≤ pairTotientMajorant (Real.log N)⁻¹ (d, e) := by
  by_cases hd : d = 0
  · subst d
    simpa [coordinateTotientTerm, oneDivisorFactor] using pairTotientMajorant_nonneg (Real.log N)⁻¹ (0, e)
  by_cases he : e = 0
  · subst e
    simpa [coordinateTotientTerm, oneDivisorFactor] using pairTotientMajorant_nonneg (Real.log N)⁻¹ (d, 0)
  have hdpos := Nat.pos_of_ne_zero hd
  have hepos := Nat.pos_of_ne_zero he
  have hnorm (n : ℕ) (hn : 0 < n) (u : ℝ) :
      ‖mellinExponential (Real.log n / Real.log N) u‖ = (n : ℝ) ^ (-(Real.log N)⁻¹) := by
    rw [mellinExponential_norm, Real.rpow_def_of_pos (by exact_mod_cast hn)]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  have hmu (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_intCast, Int.norm_eq_abs] using
      (show (|ArithmeticFunction.moebius n| : ℝ) ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))
  apply le_trans _ (pairTotientMajorant_bound hdpos hepos)
  rw [coordinateTotientTerm, oneDivisorFactor, oneDivisorFactor, norm_div, norm_mul, norm_mul, norm_mul,
    hnorm d hdpos, hnorm e hepos, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (hmu d))
    (mul_le_of_le_one_left (by positivity) (hmu e)) (by positivity) (by positivity)

def tupleTotientMajorant (k : ℕ) (ε : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) : ℝ :=
  ∏ j, pairTotientMajorant ε (x.1 j, x.2 j)

theorem tupleTotientMajorant_nonneg (k : ℕ) (ε : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    0 ≤ tupleTotientMajorant k ε x := Finset.prod_nonneg fun _ _ ↦ pairTotientMajorant_nonneg _ _

theorem tupleTotientMajorant_summable (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (tupleTotientMajorant k ε) := by
  have hcount : Measure.pi (fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) = Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    simp
  have hi : Integrable (pairTotientMajorant ε) Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pairTotientMajorant_nonneg ε _)] using pairTotientMajorant_summable hε
  have hprod := Integrable.fintype_prod (μ := fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) (fun _ ↦ hi)
  rw [hcount] at hprod
  have hs : Summable (fun x : Fin k → ℕ × ℕ ↦ ∏ i, pairTotientMajorant ε (x i)) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pairTotientMajorant_nonneg ε _)]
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

theorem tupleTotientMajorant_tsum_eq (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (∑' x : (Fin k → ℕ) × (Fin k → ℕ), tupleTotientMajorant k ε x) =
      (∑' x : ℕ × ℕ, pairTotientMajorant ε x) ^ k := by
  let e : ((Fin k → ℕ) × (Fin k → ℕ)) ≃ (Fin k → ℕ × ℕ) :=
    ⟨fun x i ↦ (x.1 i, x.2 i), fun x ↦ (fun i ↦ (x i).1, fun i ↦ (x i).2),
      (by intro x; rfl), (by intro x; funext i; rfl)⟩
  have hcount : Measure.pi (fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) = Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    simp
  have hi : Integrable (pairTotientMajorant ε) Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pairTotientMajorant_nonneg ε _)] using pairTotientMajorant_summable hε
  have hpi := Integrable.fintype_prod (μ := fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) (fun _ ↦ hi)
  rw [hcount] at hpi
  calc
    _ = ∑' x : Fin k → ℕ × ℕ, ∏ i, pairTotientMajorant ε (x i) := e.tsum_eq _
    _ = ∫ x : Fin k → ℕ × ℕ, ∏ i, pairTotientMajorant ε (x i) ∂Measure.count := (integral_count_eq_tsum hpi).symm
    _ = ∏ _i : Fin k, ∫ x, pairTotientMajorant ε x ∂Measure.count := by
      rw [← hcount]
      exact integral_fintype_prod_eq_prod (fun _ ↦ pairTotientMajorant ε)
    _ = _ := by rw [integral_count_eq_tsum hi]; simp

end

end Erdos287.SinglePrimeMoment
