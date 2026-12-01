import Erdos287.BombieriVinogradov
import BombieriVinogradov.Helpers.DirichletCharacter.PrincipalValues

/-! Exact finite character expansion of the ratio-congruence discrepancy. -/

namespace Erdos287.RatioAverage

open scoped Classical

noncomputable def characterSum (s : Finset ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℂ := ∑ n ∈ s, a n * χ (n : ZMod q)

noncomputable def coprimeMass (s : Finset ℕ) (a : ℕ → ℂ) (q : ℕ) : ℂ :=
  ∑ n ∈ s, if Nat.Coprime n q then a n else 0

/-- Actual ratio-congruence mass, with both original unit restrictions. -/
noncomputable def ratioSum (s t : Finset ℕ) (a b : ℕ → ℂ) (q : ℕ)
    (ρ : (ZMod q)ˣ) : ℂ :=
  ∑ m ∈ s, ∑ n ∈ t,
    if Nat.Coprime (m * n) q ∧ (m : ZMod q) = (ρ : ZMod q) * n then a m * b n else 0

noncomputable def ratioError (s t : Finset ℕ) (a b : ℕ → ℂ) (q : ℕ)
    (ρ : (ZMod q)ˣ) : ℂ :=
  ratioSum s t a b q ρ - coprimeMass s a q * coprimeMass t b q / (q.totient : ℂ)

theorem ratio_character_kernel (q : ℕ) [NeZero q] (ρ : (ZMod q)ˣ) (m n : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      χ (m : ZMod q) * χ⁻¹ ((ρ : ZMod q) * n)) =
      if Nat.Coprime (m * n) q ∧ (m : ZMod q) = (ρ : ZMod q) * n then (q.totient : ℂ) else 0 := by
  classical
  by_cases hn : Nat.Coprime n q
  · have hunit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
    let u : (ZMod q)ˣ := hunit.unit
    have hu : (u : ZMod q) = n := hunit.unit_spec
    have hinv (χ : DirichletCharacter ℂ q) :
        χ⁻¹ ((ρ : ZMod q) * n) = χ (((ρ : ZMod q) * n)⁻¹) := by
      rw [← hu, ← Units.val_mul, MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    calc
      _ = ∑ χ : DirichletCharacter ℂ q,
          χ (((ρ : ZMod q) * n)⁻¹) * χ (m : ZMod q) := by
        apply Finset.sum_congr rfl
        intro χ _hχ
        rw [hinv]
        ring
      _ = if (ρ : ZMod q) * n = (m : ZMod q) then (q.totient : ℂ) else 0 :=
        by
          have hs := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (ρ.isUnit.mul hunit) (m : ZMod q)
          split_ifs at hs ⊢ <;> exact hs
      _ = _ := by
        by_cases heq : (m : ZMod q) = (ρ : ZMod q) * n
        · have hm : Nat.Coprime m q := (ZMod.isUnit_iff_coprime m q).mp (heq ▸ ρ.isUnit.mul hunit)
          simp [heq, hm.mul_left hn]
        · simp [heq, Ne.symm heq]
  · have hnot : ¬ IsUnit (n : ZMod q) := fun hh => hn ((ZMod.isUnit_iff_coprime n q).mp hh)
    have hzero (χ : DirichletCharacter ℂ q) : χ⁻¹ ((ρ : ZMod q) * n) = 0 := by
      rw [map_mul, χ⁻¹.map_nonunit hnot, mul_zero]
    simp [hzero, Nat.coprime_mul_iff_left, hn]

theorem totient_mul_ratioSum (s t : Finset ℕ) (a b : ℕ → ℂ)
    (q : ℕ) [NeZero q] (ρ : (ZMod q)ˣ) :
    (q.totient : ℂ) * ratioSum s t a b q ρ =
      ∑ χ : DirichletCharacter ℂ q,
        χ⁻¹ (ρ : ZMod q) * (characterSum s a χ * characterSum t b χ⁻¹) := by
  classical
  symm
  calc
    _ = ∑ m ∈ s, ∑ n ∈ t, (a m * b n) *
        (∑ χ : DirichletCharacter ℂ q, χ (m : ZMod q) * χ⁻¹ ((ρ : ZMod q) * n)) := by
      simp_rw [characterSum, Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _hm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _hn
      apply Finset.sum_congr rfl
      intro χ _hχ
      rw [map_mul]
      ring
    _ = _ := by
      unfold ratioSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _hn
      rw [ratio_character_kernel]
      split_ifs <;> ring

theorem characterSum_principal (s : Finset ℕ) (a : ℕ → ℂ) (q : ℕ) :
    characterSum s a (1 : DirichletCharacter ℂ q) = coprimeMass s a q := by
  apply Finset.sum_congr rfl
  intro n _hn
  rw [_root_.BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]
  split_ifs <;> simp

/-- Exact nonprincipal finite Fourier expansion of the actual ratio error. -/
theorem ratioError_eq_nonprincipal (s t : Finset ℕ) (a b : ℕ → ℂ)
    (q : ℕ) [NeZero q] (ρ : (ZMod q)ˣ) :
    ratioError s t a b q ρ =
      (∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)),
        χ⁻¹ (ρ : ZMod q) * (characterSum s a χ * characterSum t b χ⁻¹)) / (q.totient : ℂ) := by
  classical
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hs := Finset.sum_erase_add (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ => χ⁻¹ (ρ : ZMod q) * (characterSum s a χ * characterSum t b χ⁻¹)) (Finset.mem_univ 1)
  rw [inv_one, MulChar.one_apply_coe, one_mul, characterSum_principal, characterSum_principal,
    ← totient_mul_ratioSum] at hs
  unfold ratioError
  apply (eq_div_iff hφ).mpr
  field_simp
  simp only [mul_assoc] at hs ⊢
  linear_combination -hs

theorem norm_ratioError_le_nonprincipal (s t : Finset ℕ) (a b : ℕ → ℂ)
    (q : ℕ) [NeZero q] (ρ : (ZMod q)ˣ) :
    ‖ratioError s t a b q ρ‖ ≤
      (∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)),
        ‖characterSum s a χ‖ * ‖characterSum t b χ⁻¹‖) / (q.totient : ℝ) := by
  rw [ratioError_eq_nonprincipal, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro χ _hχ
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_one_left (by positivity) (χ⁻¹.norm_le_one _)

end Erdos287.RatioAverage
