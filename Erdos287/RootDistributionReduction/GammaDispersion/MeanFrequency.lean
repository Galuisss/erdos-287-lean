import Erdos287.RootDistributionReduction.GammaDispersion.Residues
import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Frequency

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem productResidueMean_nonunit (q n u : ℕ) (hu : ¬ IsUnit (u : ZMod q)) :
    productResidueMean q n u = 0 := by
  have hm : ¬ IsUnit ((u : ZMod q) * (n : ZMod q)) := fun h ↦ hu (isUnit_of_mul_isUnit_left h)
  simp only [productResidueMean, hm, ite_false, mul_zero]

theorem productResidueMean_unit (q n u : ℕ) (hu : IsUnit (u : ZMod q)) :
    productResidueMean q n u = (q.totient : ℂ)⁻¹ * (if IsUnit (n : ZMod q) then 1 else 0) := by
  simp only [productResidueMean, hu.mul_left_iff]

theorem pairMeanResidue_nonunit (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (z : ZMod (Nat.lcm q₁ q₂)) (hz : ¬ IsUnit z) :
    pairDispersionResidue (false, false) q₁ q₂ c₁ c₂ m n z = 0 := by
  have hn : ¬(IsUnit (z.val : ZMod q₁) ∧ IsUnit (z.val : ZMod q₂)) := by
    intro h
    have hc := ((ZMod.isUnit_iff_coprime z.val q₁).mp h.1).mul_right
      ((ZMod.isUnit_iff_coprime z.val q₂).mp h.2)
    have hL := Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul q₁ q₂) hc
    exact hz (by simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime z.val (Nat.lcm q₁ q₂)).mpr hL)
  dsimp only [pairDispersionResidue]
  simp only [Bool.false_eq_true, ite_false]
  by_cases h₁ : IsUnit (z.val : ZMod q₁)
  · have h₂ : ¬ IsUnit (z.val : ZMod q₂) := fun h ↦ hn ⟨h₁, h⟩
    rw [productResidueMean_nonunit q₂ n z.val h₂, star_zero, mul_zero]
  · rw [productResidueMean_nonunit q₁ m z.val h₁, zero_mul]

theorem pairMeanResidue_at_unit (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (u : (ZMod (Nat.lcm q₁ q₂))ˣ) :
    pairDispersionResidue (false, false) q₁ q₂ c₁ c₂ m n u.val =
      (q₁.totient : ℂ)⁻¹ * (q₂.totient : ℂ)⁻¹ *
        (if IsUnit (m : ZMod q₁) then 1 else 0) * (if IsUnit (n : ZMod q₂) then 1 else 0) := by
  have hL : u.val.val.Coprime (Nat.lcm q₁ q₂) := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    simpa only [ZMod.natCast_zmod_val] using u.isUnit
  have h₁ := (ZMod.isUnit_iff_coprime u.val.val q₁).mpr (hL.of_dvd_right (Nat.dvd_lcm_left _ _))
  have h₂ := (ZMod.isUnit_iff_coprime u.val.val q₂).mpr (hL.of_dvd_right (Nat.dvd_lcm_right _ _))
  dsimp only [pairDispersionResidue]
  simp only [Bool.false_eq_true, ite_false, productResidueMean_unit q₁ m _ h₁,
    productResidueMean_unit q₂ n _ h₂]
  split_ifs <;> simp <;> ring

theorem pairMeanResidue_phase (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) :
    (∑ z : ZMod (Nat.lcm q₁ q₂), ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) * z) *
      pairDispersionResidue (false, false) q₁ q₂ c₁ c₂ m n z) =
      (q₁.totient : ℂ)⁻¹ * (q₂.totient : ℂ)⁻¹ * unitRamanujanPhase (Nat.lcm q₁ q₂) h *
        (if IsUnit (m : ZMod q₁) then 1 else 0) * (if IsUnit (n : ZMod q₂) then 1 else 0) := by
  rw [sum_zmod_eq_sum_units]
  · simp_rw [pairMeanResidue_at_unit]
    simp only [unitRamanujanPhase, mul_sum, sum_mul]
    apply sum_congr (by ext u; simp)
    intro u hu
    ring
  · intro z hz
    rw [pairMeanResidue_nonunit q₁ q₂ c₁ c₂ m n z hz, mul_zero]

theorem pairMeanFrequency_eq_ramanujan (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) :
    pairDispersionFrequency (false, false) ψ q₁ q₂ c₁ c₂ m n h =
      ((Nat.lcm q₁ q₂).totient : ℂ) / ((q₁.totient : ℂ) * q₂.totient) *
        unitRamanujanSchwartzFrequency ψ (Nat.lcm q₁ q₂) 1 h *
          (if IsUnit (m : ZMod q₁) then 1 else 0) * (if IsUnit (n : ZMod q₂) then 1 else 0) := by
  unfold pairDispersionFrequency periodicSchwartzFrequency unitRamanujanSchwartzFrequency
  rw [pairMeanResidue_phase]
  have hφ : (((Nat.lcm q₁ q₂).totient : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (Nat.lcm q₁ q₂))).ne'
  simp only [Nat.cast_one, isUnit_one, ite_true, mul_one]
  field_simp
  <;> ring

/-- The pure average term pays every nonzero h with its true totient denominator. -/
theorem pairMeanFrequency_l1 (ψ : 𝓢(ℝ, ℂ)) {M B : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B)
    (hzero : (∫ x : ℝ, ‖ψ x‖) ≤ M * B)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B)
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖pairDispersionFrequency (false, false) ψ q₁ q₂ c₁ c₂ m n h‖) ≤
      20 * B * ((Nat.lcm q₁ q₂).divisors.card : ℝ) ^ 2 / ((q₁.totient : ℝ) * q₂.totient) := by
  let C : ℝ := ((Nat.lcm q₁ q₂).totient : ℝ) / ((q₁.totient : ℝ) * q₂.totient)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hpoint (h : ℤ) : ‖pairDispersionFrequency (false, false) ψ q₁ q₂ c₁ c₂ m n h‖ ≤
      C * ‖unitRamanujanSchwartzFrequency ψ (Nat.lcm q₁ q₂) 1 h‖ := by
    rw [pairMeanFrequency_eq_ramanujan]
    split_ifs <;> simp only [mul_one, mul_zero, norm_zero, norm_mul, norm_div, Complex.norm_natCast]
    · exact le_rfl
    all_goals positivity
  calc
    _ ≤ ∑ h ∈ S, C * ‖unitRamanujanSchwartzFrequency ψ (Nat.lcm q₁ q₂) 1 h‖ :=
      sum_le_sum fun h _ ↦ hpoint h
    _ = C * ∑ h ∈ S, ‖unitRamanujanSchwartzFrequency ψ (Nat.lcm q₁ q₂) 1 h‖ := (mul_sum _ _ _).symm
    _ ≤ C * (20 * B * ((Nat.lcm q₁ q₂).divisors.card : ℝ) ^ 2 / (Nat.lcm q₁ q₂).totient) :=
      mul_le_mul_of_nonneg_left (unitRamanujanSchwartzFrequency_l1 ψ hM hB hzero htwo _ 1 S hS) hC
    _ = _ := by
      dsimp only [C]
      have hφ : (((Nat.lcm q₁ q₂).totient : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (Nat.lcm q₁ q₂))).ne'
      field_simp

theorem pairMeanFrequency_nonzero_l1 (ψ : 𝓢(ℝ, ℂ)) {M B : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B)
    (hzero : (∫ x : ℝ, ‖ψ x‖) ≤ M * B)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B)
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] :
    (∑' h : ℤ, ‖if h = 0 then 0 else
      pairDispersionFrequency (false, false) ψ q₁ q₂ c₁ c₂ m n h‖) ≤
      20 * B * ((Nat.lcm q₁ q₂).divisors.card : ℝ) ^ 2 / ((q₁.totient : ℝ) * q₂.totient) := by
  apply Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
  intro S
  have he : (∑ h ∈ S, ‖if h = 0 then 0 else
      pairDispersionFrequency (false, false) ψ q₁ q₂ c₁ c₂ m n h‖) =
      ∑ h ∈ S.filter (fun h : ℤ ↦ h ≠ 0),
        ‖pairDispersionFrequency (false, false) ψ q₁ q₂ c₁ c₂ m n h‖ := by
    rw [sum_filter]
    apply sum_congr rfl
    intro h hh
    by_cases hz : h = 0 <;> simp [hz]
  rw [he]
  exact pairMeanFrequency_l1 ψ hM hB hzero htwo q₁ q₂ c₁ c₂ m n _ (fun h hh ↦ (mem_filter.mp hh).2)

end

end Erdos287.PairPrimeMoment
