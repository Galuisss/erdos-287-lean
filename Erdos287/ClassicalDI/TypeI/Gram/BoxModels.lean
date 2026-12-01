import Erdos287.ClassicalDI.TypeI.Gram.NativeCostProduction
import Erdos287.ClassicalDI.TypeI.Gram.LengthSquare
import Erdos287.ClassicalDI.TypeI.Gram.KScaling

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Payment Erdos287.PairPrimeMoment

/-- Length comparisons for the literal native box and its computed determinant cap. -/
structure BoxLengths {x θ ξ ρ m : ℝ} (g : FixedScales x θ ξ ρ m)
    (d R₀ H₀ : ℕ) (Fcap L : ℝ) : Prop where
  stretch_one : 1 ≤ L
  fixed_nonneg : 0 ≤ Fcap
  fixed_cap : Fcap ≤ L * x ^ θ
  short_cap : g.C ≤ L * x ^ (ξ - ρ)
  free_cap : g.D ≤ L * x / x ^ m
  height_cap : (H₀ : ℝ) ≤ x ^ θ * x ^ ρ
  natural_cap : Fcap * d ^ 2 * R₀ * g.C / x ^ m ≤
    L ^ (3 : ℕ) * (x ^ θ * x ^ ρ * x ^ (ξ - ρ) / x ^ m)
  unit_cap : g.U ≤ L * x ^ θ
  modulus_cap : 4 * g.R ^ 2 ≤ L * (x ^ ρ) ^ 2
  determinant_cap : 2 * g.Wcap ≤ L * (x ^ ρ * H₀)

theorem BoxLengths.kernel_cap {x θ ξ ρ m : ℝ} {g : FixedScales x θ ξ ρ m}
    {d R₀ H₀ : ℕ} {Fcap L : ℝ} (b : BoxLengths g d R₀ H₀ Fcap L)
    (hx : 0 < x) (hC : 0 ≤ g.C) (hD : 0 ≤ g.D) (hW : 0 ≤ g.Wcap) :
    nativeKCap g ≤ L ^ (6 : ℕ) * CorrectedBound.correctedKSq (x ^ θ) ((x ^ ρ) ^ 2)
      (x ^ ρ * H₀) (x ^ (ξ - ρ)) (x / x ^ m) := by
  apply (correctedKSq_mono (by linarith [g.unit_lower]) (by positivity) (by positivity) hC hD
    b.unit_cap b.modulus_cap b.determinant_cap b.short_cap _).trans
  · exact correctedKSq_scale (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) b.stretch_one
  · convert b.free_cap using 1 <;> ring

theorem NativeBox.normalized_cost_unpaid {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x θ ξ ρ m : ℝ} (hN : 1 < N)
    (auxBlock : ℕ) (g : FixedScales x θ ξ ρ m) (d R₀ H₀ : ℕ) (ε : ℤ)
    (R H Cb Ns : Finset ℕ) (b : NativeBox A e N hN auxBlock g d R₀ H₀ ε R H Cb Ns)
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : TypeIRegion θ ξ ρ m)
    (Fcap L twist : ℝ) (k : BoxLengths g d R₀ H₀ Fcap L) :
    (x ^ θ) ^ (2 : ℕ) * g.C * g.D / x ^ (2 : ℕ) *
      nativeBoxCost g d R₀ H₀ ε (actualGramFrequency A e ε) (x ^ m) twist Fcap ≤
      (Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ)) ^ 2 * nativeNumericalCost x *
        ((2 * L ^ (4 : ℕ)) * ∑ i : Fin 5, x ^ gramTypeIExponents θ ξ ρ m i) ^ 2 := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hC0 : 0 < g.C := zero_lt_one.trans_le b.short_one
  have hD0 : 0 ≤ g.D := zero_le_one.trans b.free_one
  have hd0 : (0 : ℝ) < d := by exact_mod_cast b.divisor_pos
  have hR0 : (0 : ℝ) < R₀ := by
    have hr : 0 < (d : ℝ) * R₀ := by
      rw [← b.long_eq]
      exact (Real.rpow_pos_of_pos hx0 _).trans_le g.long_lo
    exact pos_of_mul_pos_right hr hd0.le
  have hH0 : (0 : ℝ) < H₀ := by exact_mod_cast b.height_pos
  have hFcap0 := k.fixed_nonneg
  have hnat : 0 ≤ Fcap * d ^ 2 * R₀ * g.C / x ^ m := by positivity
  let a := firstNaturalGain (Fcap * d ^ 2 * R₀ * g.C / x ^ m) H₀
  have ha := firstNaturalGain_bounds hnat hH0
  have hK : 0 ≤ nativeKCap g := CorrectedBound.correctedKSq_nonneg
    (by linarith [g.unit_lower]) (by positivity) (by linarith [b.cap_one]) hC0.le hD0
  have hsq := lengthSquare_unpaid hx h hD0 (by exact_mod_cast b.divisor_pos) hR0 hC0 hH0.le
    ha.1 ha.2.1 k.fixed_nonneg hK k.stretch_one k.free_cap k.fixed_cap k.short_cap
    (firstNaturalGain_diagonal hnat hH0) (firstNaturalGain_fourth_height hnat hH0)
    k.height_cap (ha.2.2.trans k.natural_cap)
    (k.kernel_cap hx0 hC0.le hD0 (by linarith [b.cap_one]))
  have hc := b.native_cost_two_terms A e hN auxBlock g d R₀ H₀ ε R H Cb Ns hx h
  let E := Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ)
  let P := (x ^ θ) ^ (2 : ℕ) * g.C * g.D / x ^ (2 : ℕ)
  have hcoeff : 0 ≤ P * (x ^ m / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2 * (E * a) ^ 2 := by
    dsimp only [P]
    positivity
  have hh := mul_le_mul_of_nonneg_left hc hcoeff
  change P * nativeBoxCost g d R₀ H₀ ε (actualGramFrequency A e ε) (x ^ m) twist Fcap ≤
    E ^ 2 * nativeNumericalCost x * _
  have he : P * nativeBoxCost g d R₀ H₀ ε (actualGramFrequency A e ε) (x ^ m) twist Fcap =
      (P * (x ^ m / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2 * (E * a) ^ 2) *
        nativeGramCost g R₀ H₀ (nativeModulusIndex d R₀)
          (nativeDeterminantIndex (actualGramFrequency A e ε) R₀ H₀) := by
    unfold nativeBoxCost
    change P * ((x ^ m / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2 * (E * a) ^ 2 * _) = _
    ring
  rw [he]
  apply hh.trans
  have he' : P * (x ^ m / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2 * (E * a) ^ 2 *
      (nativeNumericalCost x * (g.C * g.D * R₀ * H₀ + (R₀ : ℝ) * H₀ * Real.sqrt (nativeKCap g))) =
      E ^ 2 * nativeNumericalCost x * lengthSquare (x ^ θ) g.D (x ^ m) d R₀ g.C x H₀ a (nativeKCap g) := by
    unfold P lengthSquare outerGramFactor
    field_simp <;> ring
  rw [he']
  exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg _) (by unfold nativeNumericalCost; positivity))

end
end Erdos287.ClassicalDI.TypeI.Gram
