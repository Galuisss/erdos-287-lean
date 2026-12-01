import Erdos287.RatioAverage.LargeConductors
import BombieriVinogradov.Helpers.DirichletCharacter.ConductorSumReindex
import BombieriVinogradov.Helpers.Nat.WeightedDivisorTotient

/-! Primitive conductors retain the exact complementary-modulus unit condition. -/

namespace Erdos287.RatioAverage

open scoped Classical
open _root_.BombieriVinogradov.LargeSieve
open _root_.BombieriVinogradov.VaughanMeanValue

theorem changeLevel_nat_eq_coprime {r N : ℕ} [NeZero N]
    (hr : r ∣ N) (χ : DirichletCharacter ℂ r) (n : ℕ) :
    (DirichletCharacter.changeLevel hr χ) (n : ZMod N) =
      if Nat.Coprime n (N / r) then χ (n : ZMod r) else 0 := by
  have hiff : Nat.Coprime n N ↔ Nat.Coprime n r ∧ Nat.Coprime n (N / r) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hr]
    exact Nat.coprime_mul_iff_right
  by_cases hd : Nat.Coprime n (N / r)
  · rw [ite_eq_left hd]
    by_cases hn : Nat.Coprime n r
    · have hN := hiff.mpr ⟨hn, hd⟩
      simpa only [Int.cast_natCast] using
        DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hr (Nat.isCoprime_iff_coprime.mpr hN)
    · have hN : ¬ Nat.Coprime n N := fun hh => hn (hiff.mp hh).1
      rw [(DirichletCharacter.changeLevel hr χ).map_nonunit
        (fun hh => hN ((ZMod.isUnit_iff_coprime n N).mp hh)),
        χ.map_nonunit (fun hh => hn ((ZMod.isUnit_iff_coprime n r).mp hh))]
  · rw [ite_eq_right hd]
    exact (DirichletCharacter.changeLevel hr χ).map_nonunit
      (fun hh => hd (hiff.mp ((ZMod.isUnit_iff_coprime n N).mp hh)).2)

theorem characterSum_changeLevel {r N : ℕ} [NeZero N]
    (hr : r ∣ N) (χ : DirichletCharacter ℂ r) (s : Finset ℕ) (a : ℕ → ℂ) :
    characterSum s a (DirichletCharacter.changeLevel hr χ) =
      characterSum s (fun n => if Nat.Coprime n (N / r) then a n else 0) χ := by
  apply Finset.sum_congr rfl
  intro n _hn
  dsimp only
  rw [changeLevel_nat_eq_coprime]
  split_ifs <;> simp

noncomputable def nonprincipalPrimitiveProductNorm (a b : ℕ → ℂ) (M r : ℕ) : ℝ :=
  ∑ χ ∈ (primitiveCharacters r).erase 1,
    ‖characterSum (Finset.Icc 1 M) a χ‖ * ‖characterSum (Finset.Icc 1 M) b χ⁻¹‖

theorem nonprincipalPrimitiveProductNorm_nonneg (a b : ℕ → ℂ) (M r : ℕ) :
    0 ≤ nonprincipalPrimitiveProductNorm a b M r := Finset.sum_nonneg fun _ _ => by positivity

theorem nonprincipalPrimitiveProductNorm_le (a b : ℕ → ℂ) (M r : ℕ) :
    nonprincipalPrimitiveProductNorm a b M r ≤ primitiveProductNorm a b M r :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)

theorem nonprincipal_bilinear_conductor_reduction (a b : ℕ → ℂ) (M N : ℕ) [NeZero N] :
    (∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ N)),
      ‖characterSum (Finset.Icc 1 M) a χ‖ * ‖characterSum (Finset.Icc 1 M) b χ⁻¹‖) =
      ∑ r ∈ N.divisors,
        nonprincipalPrimitiveProductNorm
          (fun n => if Nat.Coprime n (N / r) then a n else 0)
          (fun n => if Nat.Coprime n (N / r) then b n else 0) M r := by
  let F : (r : ℕ) → DirichletCharacter ℂ r → ℝ := fun r χ =>
    ‖characterSum (Finset.Icc 1 M) (fun n => if Nat.Coprime n (N / r) then a n else 0) χ‖ *
      ‖characterSum (Finset.Icc 1 M) (fun n => if Nat.Coprime n (N / r) then b n else 0) χ⁻¹‖
  calc
    _ = ∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ N)), F χ.conductor χ.primitiveCharacter := by
      apply Finset.sum_congr rfl
      intro χ _hχ
      have ha : characterSum (Finset.Icc 1 M) a χ =
          characterSum (Finset.Icc 1 M)
            (fun n => if Nat.Coprime n (N / χ.conductor) then a n else 0) χ.primitiveCharacter := by
        conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
        exact characterSum_changeLevel _ _ _ _
      have hbinv : χ⁻¹ = DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ := by
        rw [map_inv, χ.changeLevel_primitiveCharacter]
      have hb : characterSum (Finset.Icc 1 M) b χ⁻¹ =
          characterSum (Finset.Icc 1 M)
            (fun n => if Nat.Coprime n (N / χ.conductor) then b n else 0) χ.primitiveCharacter⁻¹ := by
        rw [hbinv]
        exact characterSum_changeLevel _ _ _ _
      rw [ha, hb]
    _ = _ := _root_.BombieriVinogradov.DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors F

noncomputable def highConductorRatioMean (a b : ℕ → ℂ) (M R H : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 H, ∑ r ∈ q.divisors,
    if R < r then
      nonprincipalPrimitiveProductNorm
        (fun n => if Nat.Coprime n (q / r) then a n else 0)
        (fun n => if Nat.Coprime n (q / r) then b n else 0) M r / q.totient
    else 0

/-- The true large-conductor part of the ratio error, averaged over ambient moduli. -/
theorem highConductorRatioMean_le (a b : ℕ → ℂ) (M R H : ℕ)
    (hR : 1 ≤ R) (hRH : R ≤ H) :
    highConductorRatioMean a b M R H ≤
      (1 + Real.log H) ^ 2 *
        ((36 * Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) *
          (2 * (M : ℝ) / R + 2 * H)) := by
  let P : ℕ → ℕ → ℝ := fun r d =>
    primitiveProductNorm (fun n => if Nat.Coprime n d then a n else 0)
      (fun n => if Nat.Coprime n d then b n else 0) M r
  let C : ℝ := (36 * Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) *
    (2 * (M : ℝ) / R + 2 * H)
  have hP (r d : ℕ) : 0 ≤ P r d := primitiveProductNorm_nonneg _ _ _ _
  have hfirst : highConductorRatioMean a b M R H ≤
      ∑ r ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
        if R < r then (P r d / r.totient) * (1 / (d.totient : ℝ)) else 0 := by
    apply _root_.BombieriVinogradov.sum_divisors_le_sum_product
    · intro q r hq hr
      have hq' : q ∈ Finset.Icc 1 H := hq
      have hr' : r ∈ q.divisors := hr
      split_ifs with hcut
      · apply (div_le_div_of_nonneg_right (nonprincipalPrimitiveProductNorm_le _ _ _ _) (Nat.cast_nonneg _)).trans
        exact _root_.BombieriVinogradov.div_totient_le_divisor_quotient_weight
          (by have := (Finset.mem_Icc.mp hq').1; omega) (Nat.dvd_of_mem_divisors hr') (Nat.pos_of_mem_divisors hr')
          (P r (q / r)) (hP _ _)
      · exact le_rfl
    · intro r d _hr _hd
      split_ifs
      · exact mul_nonneg (div_nonneg (hP _ _) (Nat.cast_nonneg _)) (by positivity)
      · exact le_rfl
  have hI : (Finset.Icc 1 H).filter (fun r => R < r) = Finset.Ioc R H := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
        if R < r then (P r d / r.totient) * (1 / (d.totient : ℝ)) else 0 := hfirst
    _ = ∑ d ∈ Finset.Icc 1 H, (1 / (d.totient : ℝ)) *
        (∑ r ∈ Finset.Ioc R H, P r d / r.totient) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _hd
      rw [← hI, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      split_ifs <;> ring
    _ ≤ ∑ d ∈ Finset.Icc 1 H, (1 / (d.totient : ℝ)) * C := by
      apply Finset.sum_le_sum
      intro d _hd
      exact mul_le_mul_of_nonneg_left
        (primitive_product_large_conductors_coprime a b M d R H hR hRH) (by positivity)
    _ = (∑ d ∈ Finset.Icc 1 H, 1 / (d.totient : ℝ)) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (_root_.BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq H) (by dsimp [C]; positivity)

end Erdos287.RatioAverage
