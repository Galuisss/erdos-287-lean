import Erdos287.ClassicalDI.TypeI.Gram.ActualGamma
import Erdos287.ClassicalDI.TypeI.DensityGain

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Set MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Arithmetic support and length data of one actual signed first-frequency box. -/
structure NativeBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (auxBlock : ℕ)
    {x θ ξ ρ m : ℝ} (g : FixedScales x θ ξ ρ m)
    (d R₀ H₀ : ℕ) (ε : ℤ) (R H Cb Ns : Finset ℕ) : Prop where
  free_one : 1 ≤ g.D
  short_one : 1 ≤ g.C
  cap_one : 1 ≤ g.Wcap
  divisor_pos : 0 < d
  height_pos : 0 < H₀
  fixed_long : ∀ a : ActualAux A e N hN auxBlock, firstFixedModulus A e a.val ≤ R₀
  fixed_height : ∀ a : ActualAux A e N hN auxBlock, firstFixedModulus A e a.val * H₀ ≤ R₀
  frequency_ne : actualGramFrequency A e ε ≠ 0
  long_support : R ⊆ Ico R₀ (2 * R₀)
  height_support : H ⊆ Ico H₀ (2 * H₀)
  short_support : ∀ c ∈ Cb, g.C ≤ c ∧ (c : ℝ) ≤ 2 * g.C
  free_support : ∀ v ∈ Ns, g.D ≤ v ∧ (v : ℝ) ≤ 2 * g.D
  long_eq : g.R = (d : ℝ) * R₀
  cap_eq : g.Wcap = 4 * ((actualGramFrequency A e ε).natAbs : ℝ) * R₀ * H₀
  unit_support : ∀ a : ActualAux A e N hN auxBlock, actualGramUnit A e a.val ∈ typeISecondWindowPNats g.U
  scale_bound : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ x ^ (3 : ℕ)
  row_support : ∀ r ∈ R, 0 < r ∧ ((d * r : ℕ) : ℝ) ≤ x ^ (3 : ℕ)
  height_support_pos : ∀ h ∈ H, 0 < h
  product_bound : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ x ^ (3 : ℕ)

def nativeBoxCost {x θ ξ ρ m : ℝ} (g : FixedScales x θ ξ ρ m)
    (d R₀ H₀ : ℕ) (ε : ℤ) (A₀ : ℤ) (M twist Fcap : ℝ) : ℝ :=
  (M / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2 *
    (Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ) *
      firstNaturalGain (Fcap * d ^ 2 * R₀ * g.C / M) H₀) ^ 2 *
    nativeGramCost g R₀ H₀ (nativeModulusIndex d R₀)
      (nativeDeterminantIndex A₀ R₀ H₀)

theorem nativeGramCost_nonneg {x θ ξ ρ m : ℝ} (g : FixedScales x θ ξ ρ m)
    (hx : 0 ≤ x) (hC : 0 ≤ g.C) (hD : 0 ≤ g.D) (R₀ H₀ Jv Jw : ℕ) :
    0 ≤ nativeGramCost g R₀ H₀ Jv Jw := by
  unfold nativeGramCost
  positivity

theorem nativeBoxCost_nonneg {x θ ξ ρ m : ℝ} (g : FixedScales x θ ξ ρ m)
    (hx : 0 ≤ x) (hC : 0 ≤ g.C) (hD : 0 ≤ g.D)
    (d R₀ H₀ : ℕ) (ε A₀ : ℤ) (M twist Fcap : ℝ) :
    0 ≤ nativeBoxCost g d R₀ H₀ ε A₀ M twist Fcap :=
  mul_nonneg (by positivity) (nativeGramCost_nonneg g hx hC hD _ _ _ _)

theorem NativeBox.gamma_gain_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x θ ξ ρ m : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (h : Payment.TypeIRegion θ ξ ρ m) (hm : m ≤ θ + ξ + 1 / 100)
    (auxBlock : ℕ) (g : FixedScales x θ ξ ρ m)
    (f : ArithmeticFunction ℂ) (hf : ∀ k, ‖f k‖ ≤ (k.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d R₀ H₀ : ℕ) (ε : ℤ) (hε : |ε| = 1) (M twist Fcap : ℝ) (hM : 0 < M)
    (R H Cb Ns : Finset ℕ)
    (b : NativeBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock
      g d R₀ H₀ ε R H Cb Ns)
    (hFcap : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
      (firstFixedModulus A e a.val : ℝ) ≤ Fcap) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    actualSignedGammaSquare A e N hN1 auxBlock f d ε M twist R H Cb Ns ≤
      (2 : ℝ) ^ auxBlock * N ^ (2 * DITail.omega) *
        nativeBoxCost g d R₀ H₀ ε (actualGramFrequency A e ε) M twist Fcap := by
  classical
  intro hN1
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := Threshold.pos_of_quarter_le hx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast b.divisor_pos
  have hH0 : (0 : ℝ) < H₀ := by exact_mod_cast b.height_pos
  have hC0 : 0 < g.C := zero_lt_one.trans_le b.short_one
  let B := nativeGramCost g R₀ H₀ (nativeModulusIndex d R₀)
    (nativeDeterminantIndex (actualGramFrequency A e ε) R₀ H₀)
  let I := Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ) *
    firstNaturalGain (Fcap * d ^ 2 * R₀ * g.C / M) H₀
  let P := (M / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2
  have hB : 0 ≤ B := nativeGramCost_nonneg g hx0.le (by linarith [b.short_one])
    (by linarith [b.free_one]) _ _ _ _
  have hI : 0 ≤ I := by dsimp only [I, firstNaturalGain]; positivity
  have hbase := actualSignedGammaSquare_native_M0 A e hN hx h hm auxBlock (fun _ => g)
    (fun _ => b.free_one) (fun _ => b.short_one) (fun _ => b.cap_one) f hf d R₀ H₀
    b.divisor_pos b.height_pos b.fixed_long b.fixed_height ε b.frequency_ne M twist hM.le
    R H Cb Ns b.long_support b.height_support (fun _ => b.short_support)
    (fun _ => b.free_support) (fun _ => b.long_eq) (fun _ => b.cap_eq) b.unit_support
    b.scale_bound b.row_support b.height_support_pos b.product_bound
  change _ ≤ ∑ a : ActualAux A e N hN1 auxBlock,
    P * N ^ DITail.omega * actualFirstRootMass A e N hN1 a.val a.coprime *
      (∫ ζ : ℝ, ‖typeIFirstMellinDensity DICutoff.order twist
        ((ε : ℝ) * M * H₀ / ((firstFixedModulus A e a.val : ℝ) * d ^ 2 * R₀ * g.C)) ζ‖) ^ 2 * B at hbase
  have hpoint (a : ActualAux A e N hN1 auxBlock) :
      (∫ ζ : ℝ, ‖typeIFirstMellinDensity DICutoff.order twist
        ((ε : ℝ) * M * H₀ / ((firstFixedModulus A e a.val : ℝ) * d ^ 2 * R₀ * g.C)) ζ‖) ≤ I := by
    have hF0 : (0 : ℝ) < firstFixedModulus A e a.val := by exact_mod_cast NeZero.pos _
    have hR0 : (0 : ℝ) < R₀ := by exact_mod_cast (NeZero.pos _).trans_le (b.fixed_long a)
    have hnat : 0 < (firstFixedModulus A e a.val : ℝ) * d ^ 2 * R₀ * g.C / M := by positivity
    have hcap : (firstFixedModulus A e a.val : ℝ) * d ^ 2 * R₀ * g.C / M ≤
        Fcap * d ^ 2 * R₀ * g.C / M := by
      apply div_le_div_of_nonneg_right _ hM.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hFcap a) (sq_nonneg _)) (Nat.cast_nonneg _)) hC0.le
    have ha : |(ε : ℝ) * M * H₀ /
        ((firstFixedModulus A e a.val : ℝ) * d ^ 2 * R₀ * g.C)| =
        H₀ / ((firstFixedModulus A e a.val : ℝ) * d ^ 2 * R₀ * g.C / M) := by
      have hs : |(ε : ℝ)| = 1 := by exact_mod_cast hε
      rw [abs_div, abs_mul, abs_mul, hs, one_mul, abs_of_pos hM, abs_of_pos hH0,
        abs_of_pos (by positivity : (0 : ℝ) < (firstFixedModulus A e a.val : ℝ) * d ^ 2 * R₀ * g.C)]
      field_simp
    exact firstDensity_l1_gain_exp twist hnat hcap hH0 ha
  have hs := sum_le_sum (s := (univ : Finset (ActualAux A e N hN1 auxBlock)))
    (fun a _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (integral_nonneg fun _ => norm_nonneg _) (hpoint a) 2)
        (show 0 ≤ P * N ^ DITail.omega * actualFirstRootMass A e N hN1 a.val a.coprime by
          dsimp only [P, actualFirstRootMass]
          positivity)) hB)
  apply (hbase.trans hs).trans
  rw [show (∑ a : ActualAux A e N hN1 auxBlock,
      P * N ^ DITail.omega * actualFirstRootMass A e N hN1 a.val a.coprime * I ^ 2 * B) =
      (P * N ^ DITail.omega * I ^ 2 * B) *
        ∑ a : ActualAux A e N hN1 auxBlock, actualFirstRootMass A e N hN1 a.val a.coprime by
    simp only [mul_sum]; apply sum_congr rfl; intro a _; ring]
  have hh := mul_le_mul_of_nonneg_left (actualAuxRootMass_sum_M0 A e hN auxBlock)
    (show 0 ≤ P * N ^ DITail.omega * I ^ 2 * B by positivity)
  apply hh.trans_eq
  unfold nativeBoxCost
  change _ = (2 : ℝ) ^ auxBlock * N ^ (2 * DITail.omega) * (P * I ^ 2 * B)
  rw [show (2 * DITail.omega) = DITail.omega + DITail.omega by ring, Real.rpow_add hN0]
  change P * N ^ DITail.omega * I ^ 2 * B * ((2 : ℝ) ^ auxBlock * N ^ DITail.omega) = _
  ring

end
end Erdos287.ClassicalDI.TypeI.Gram
