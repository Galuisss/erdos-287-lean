import Erdos287.RootDistributionReduction.RootRegionValues

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients AffineDivisorMean TypeIIDeletions

attribute [local irreducible] sieveDimension M26

def rootControlExponent : ℕ := 2 * (10 ^ 18 + 100)

private theorem rootControlExponent_bound_of_exp {e : ℕ} (he : 60 ≤ e) :
    2 * rootControlExponent ≤ 26 * 2 ^ e := by
  have hs : 2 * rootControlExponent ≤ 26 * 2 ^ 60 := by norm_num [rootControlExponent]
  exact hs.trans (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_right (by decide : 0 < 2) he))

theorem rootControlExponent_bound : 2 * rootControlExponent ≤ sieveDimension := by
  delta sieveDimension
  exact rootControlExponent_bound_of_exp (by decide : 60 ≤ 16000000)

def rootRegionF (A : IntegerTemplate sieveDimension) : ℝ :=
  10 ^ 98 * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus

theorem rootRegionF_ge_modulus (A : IntegerTemplate sieveDimension) : (A.modulus : ℝ) ≤ rootRegionF A := by
  have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by exact_mod_cast preSieveModulus_pos _ _
  calc
    _ = 1 * (A.modulus : ℝ) * 1 := by ring
    _ ≤ _ := by unfold rootRegionF; gcongr <;> norm_num

theorem rootRegionF_budget (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) :
    Real.log (100 * rootRegionF A * sieveDimension) ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6) := by
  have he : 100 * rootRegionF A * sieveDimension =
      (10 : ℝ) ^ 100 * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension := by
    unfold rootRegionF
    have hp : (100 : ℝ) * 10 ^ 98 = 10 ^ 100 := by norm_num
    calc
      _ = ((100 : ℝ) * 10 ^ 98) * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension := by ring
      _ = _ := by rw [hp]
  rw [he]
  exact log_preSieve_budget sieveDimension_ge_26 A.modulus_pos hD

theorem root_box_value_control_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {u s v : ℕ} (hu : 0 < u) (hs : 0 < s)
    (hmj : A.primeSlopes (e (.inl 1)) ≤ u * v) (hmN : ((u * v : ℕ) : ℝ) ≤ N ^ (2 : ℕ))
    (hmod : ((u * v : ℕ) : ZMod s) = (templateRootDifference A (e (.inl 0)) (e (.inl 1)) : ZMod s)) :
    ∀ l ∈ dispersionFactorSet (Finset.univ : Finset (Fin n)),
      dispersionValue (fun l ↦ A.primeSlopes (e (.inr l)))
        (fun l ↦ scaledPrimeVariableIntercept A (e (.inl 0)) (e (.inl 1)) (e (.inr l))) u s
        (templateRootDifference A (e (.inl 0)) (e (.inl 1))) v l ≠ 0 ∧
      ((dispersionValue (fun l ↦ A.primeSlopes (e (.inr l)))
        (fun l ↦ scaledPrimeVariableIntercept A (e (.inl 0)) (e (.inl 1)) (e (.inr l))) u s
        (templateRootDifference A (e (.inl 0)) (e (.inl 1))) v l).natAbs : ℝ) ≤ N ^ (3 : ℕ) := by
  have hmpos : 0 < u * v := (A.primeSlopes_pos _).trans_le hmj
  have hvpos : 0 < v := by
    by_contra hv
    have hz : v = 0 := Nat.eq_zero_of_not_pos hv
    exact (Nat.ne_of_gt hmpos) (by rw [hz, mul_zero])
  have hvle : v ≤ u * v := Nat.le_of_dvd hmpos (dvd_mul_left v u)
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hNc : N ^ (2 : ℕ) ≤ N ^ (3 : ℕ) := pow_le_pow_right₀ hN1 (by omega)
  have hq := root_quotient_values_M26 A hD hN (e (.inl 0)) (e (.inl 1)) hs hmj hmN hmod
  intro l hl
  cases l with
  | inl b =>
    by_cases hb : b = 0
    · simp only [dispersionValue, Sum.elim_inl, hb, ite_true, Int.natAbs_natCast]
      exact ⟨by exact_mod_cast hvpos.ne', (by exact_mod_cast hvle : (v : ℝ) ≤ ((u * v : ℕ) : ℝ)).trans (hmN.trans hNc)⟩
    · simpa only [dispersionValue, Sum.elim_inl, hb, ite_false, Nat.cast_mul] using And.intro hq.1.ne' hq.2
  | inr l =>
    rw [root_dispersion_affine_value]
    exact ⟨(scaledPrimeVariableValue_pos A _ _ _ hmj).ne', scaledPrimeVariableValue_cube_bound_M26 A hD hN _ _ _ hmj hmN⟩

/-- The literal two-column root region for actual long/short dyadic boxes.
All remaining inputs are inequalities between these explicit box lengths. -/
def actualTypeIIRegion {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
    (hS8 : 8 ≤ (2 : ℝ) ^ b)
    (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
    (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
    (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
    (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
    (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a) : Region (Fin n) := by
  classical
  let j := e (.inl 1)
  let M : ℝ := (A.primeSlopes j : ℝ) * 2 ^ c
  let V : ℝ := (2 : ℝ) ^ a
  let S : ℝ := (2 : ℝ) ^ b
  let Umax := 2 * A.primeSlopes j * 2 ^ c
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hV0 : 0 ≤ V := by positivity
  have hUeq : (Umax : ℝ) = 2 * M := by dsimp [Umax, M]; push_cast; ring
  have hSM : S ≤ M := hSV.trans hVM
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hNc : N ^ (2 : ℕ) ≤ N ^ (3 : ℕ) := pow_le_pow_right₀ hN1 (by omega)
  have hUbound : (Umax : ℝ) ≤ N ^ (2 : ℕ) := by
    have hpow : (1 : ℝ) ≤ 2 ^ (a + 1) := one_le_pow₀ (by norm_num)
    have hh := le_mul_of_one_le_right (show (0 : ℝ) ≤ Umax by positivity) hpow
    exact hh.trans (by simpa only [Umax, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hprod)
  have hsS : ((2 ^ (b + 1) - 1 : ℕ) : ℝ) ≤ 2 * S := by
    have hh : (2 ^ (b + 1) - 1 : ℕ) ≤ 2 * 2 ^ b := by rw [pow_succ]; omega
    dsimp [S]
    exact_mod_cast hh
  have hsbound : ((2 ^ (b + 1) - 1 : ℕ) : ℝ) ≤ Umax := by
    apply hsS.trans
    rw [hUeq]
    exact mul_le_mul_of_nonneg_left hSM (by norm_num)
  have hF1 : 1 ≤ rootRegionF A := (by exact_mod_cast A.modulus_pos : (1 : ℝ) ≤ A.modulus).trans (rootRegionF_ge_modulus A)
  have hcard : n ≤ sieveDimension := by
    have hh := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hh
    omega
  have hpayload (z : Bool) (u s : ℕ) (hu : u ∈ Finset.Icc 1 Umax)
      (hs : s ∈ (Finset.Icc (2 ^ b) (2 ^ (b + 1) - 1)).filter
        (fun s ↦ IsUnit (templateRootDifference A (e (.inl 0)) j : ZMod s)))
      (v : ℕ) (hv : v ∈ dispersionProgression (2 ^ a - 1) (2 ^ a) u s (templateRootDifference A (e (.inl 0)) j)) :
      ∀ l ∈ dispersionFactorSet (Finset.univ : Finset (Fin n)),
        dispersionValue (fun l ↦ A.primeSlopes (e (.inr l)))
          (fun l ↦ scaledPrimeVariableIntercept A (e (.inl 0)) j (e (.inr l))) u s
          (templateRootDifference A (e (.inl 0)) j) v l ≠ 0 ∧
        ((dispersionValue (fun l ↦ A.primeSlopes (e (.inr l)))
          (fun l ↦ scaledPrimeVariableIntercept A (e (.inl 0)) j (e (.inr l))) u s
          (templateRootDifference A (e (.inl 0)) j) v l).natAbs : ℝ) ≤ N ^ (3 : ℕ) := by
    have hspos : 0 < s := (Nat.two_pow_pos b).trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    have hvData := (dispersionProgression_mem _ _ _ _ _ _).mp hv
    have hvI := Finset.mem_Ioc.mp hvData.1
    have hapos : 0 < 2 ^ a := Nat.two_pow_pos a
    have hvlo : 2 ^ a ≤ v := by omega
    have hvhi : v ≤ 2 ^ (a + 1) := by rw [pow_succ]; omega
    have hu0 : 0 < u := (Finset.mem_Icc.mp hu).1
    have hv0 : 0 < v := hapos.trans_le hvlo
    have hvprod : v ≤ u * v := Nat.le_of_dvd (Nat.mul_pos hu0 hv0) (dvd_mul_left v u)
    have hmj : A.primeSlopes j ≤ u * v := hVj.trans (hvlo.trans hvprod)
    have hmN : ((u * v : ℕ) : ℝ) ≤ N ^ (2 : ℕ) := by
      apply (show ((u * v : ℕ) : ℝ) ≤ (Umax : ℝ) * (2 : ℝ) ^ (a + 1) by
        exact_mod_cast Nat.mul_le_mul (Finset.mem_Icc.mp hu).2 hvhi).trans
      simpa only [Umax, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hprod
    exact root_box_value_control_M26 A e hD hN hu0 hspos hmj hmN hvData.2
  refine {
    factors := Finset.univ
    slope := fun l ↦ A.primeSlopes (e (.inr l))
    intercept := fun l ↦ scaledPrimeVariableIntercept A (e (.inl 0)) j (e (.inr l))
    lowerN := fun _ ↦ 2 ^ a - 1
    lengthN := fun _ ↦ 2 ^ a
    uMax := Umax
    sMin := 2 ^ b
    sMax := 2 ^ (b + 1) - 1
    coefficientHeight := A.modulus ^ 2
    exponent := rootControlExponent
    root := templateRootDifference A (e (.inl 0)) j
    x := N
    M := M
    S := S
    V := V
    F := rootRegionF A
    common_start := hN
    exponent_bound := rootControlExponent_bound
    factor_count := by simpa only [Finset.card_univ, Fintype.card_fin] using hcard
    M_nonneg := hM0
    S_large := hS8
    V_nonneg := hV0
    V_le_M := hVM
    S_le_M := hSM
    u_range := by rw [hUeq]; linarith
    s_upper := hsS.trans (by
      have hs0 : 0 ≤ S := by dsimp [S]; positivity
      linarith)
    s_lower := by dsimp [S]; push_cast; nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) b]
    u_value_bound := hUbound.trans hNc
    s_value_bound := hsbound.trans (hUbound.trans hNc)
    scale_separation := hsep
    n_start := ?_
    n_end_lower := ?_
    n_end_upper := ?_
    height_pos := pow_pos A.modulus_pos 2
    F_pos := hF1
    height_bound := ?_
    fixed_budget := rootRegionF_budget A hD
    slopes := ?_
    nonzero := fun z u s hu hs v hv l hl ↦ (hpayload z u s hu hs v hv l hl).1
    values := fun z u s hu hs v hv l hl ↦ (hpayload z u s hu hs v hv l hl).2 }
  · intro z
    have he : (2 ^ a - 1 + 1 : ℕ) = 2 ^ a := Nat.sub_add_cancel (Nat.one_le_two_pow)
    rw [he]
    dsimp [V]
    push_cast
    nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a]
  · intro z
    have hh : 2 ^ a ≤ (2 ^ a - 1 + 2 ^ a : ℕ) := by have := Nat.two_pow_pos a; omega
    have hhR : V ≤ ((2 ^ a - 1 + 2 ^ a : ℕ) : ℝ) := by dsimp [V]; exact_mod_cast hh
    linarith only [hhR, hV0]
  · intro z
    have hh : (2 ^ a - 1 + 2 ^ a : ℕ) ≤ 2 * 2 ^ a := by omega
    have hhR : ((2 ^ a - 1 + 2 ^ a : ℕ) : ℝ) ≤ 2 * V := by dsimp [V]; exact_mod_cast hh
    linarith only [hhR, hV0]
  · simp only [Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) (rootRegionF_ge_modulus A) 2).trans (pow_le_pow_right₀ hF1 (by omega))
  · intro l hl
    refine ⟨A.primeSlopes_pos _, ?_⟩
    apply (Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus _)).trans
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left A.modulus (show 1 ≤ A.modulus from A.modulus_pos)

end

end Erdos287.PairPrimeMoment
