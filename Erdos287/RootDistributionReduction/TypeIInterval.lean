import Erdos287.RootDistributionReduction.DoubleRootCRT

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaynardSieve

def rootIntervalCount (q : ℕ) (a L R : ℤ) : ℝ := by
  classical
  exact ∑ u ∈ Ioc L R, if u ≡ a [ZMOD q] then 1 else 0

theorem rootIntervalCount_error {q : ℕ} (hq : 0 < q) (a L R : ℤ) (hLR : L ≤ R) :
    |rootIntervalCount q a L R - ((R : ℝ) - L) / q| ≤ 1 := by
  have he : rootIntervalCount q a L R = (#{u ∈ Ioc L R | u ≡ a [ZMOD q]} : ℝ) := by
    classical
    simp [rootIntervalCount]
  rw [he]
  exact residueCount_error L R q a hLR (by exact_mod_cast hq)

def unitRootMean (q : ℕ) [NeZero q] (L R : ℤ) : ℝ :=
  (q.totient : ℝ)⁻¹ * ∑ a : (ZMod q)ˣ, rootIntervalCount q (a.val.val : ℤ) L R

theorem unitRootMean_error (q : ℕ) [NeZero q] (L R : ℤ) (hLR : L ≤ R) :
    |unitRootMean q L R - ((R : ℝ) - L) / q| ≤ 1 := by
  classical
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have heq : unitRootMean q L R - ((R : ℝ) - L) / q =
      (q.totient : ℝ)⁻¹ * ∑ a : (ZMod q)ˣ,
        (rootIntervalCount q (a.val.val : ℤ) L R - ((R : ℝ) - L) / q) := by
    simp only [unitRootMean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ZMod.card_units_eq_totient,
      mul_sub]
    field_simp
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hφ)]
  calc
    _ ≤ (q.totient : ℝ)⁻¹ * ∑ _a : (ZMod q)ˣ, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha ↦
        rootIntervalCount_error (NeZero.pos q) _ L R hLR)) (by positivity)
    _ = 1 := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]; exact inv_mul_cancel₀ hφ.ne'

theorem rootIntervalCount_sub_unitMean (q : ℕ) [NeZero q] (a L R : ℤ) (hLR : L ≤ R) :
    |rootIntervalCount q a L R - unitRootMean q L R| ≤ 2 := by
  have heq : rootIntervalCount q a L R - unitRootMean q L R =
      (rootIntervalCount q a L R - ((R : ℝ) - L) / q) -
        (unitRootMean q L R - ((R : ℝ) - L) / q) := by ring
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add (rootIntervalCount_error (NeZero.pos q) a L R hLR)
    (unitRootMean_error q L R hLR)).trans_eq (by norm_num))

theorem sum_unit_indicators (q : ℕ) [NeZero q] (z : ZMod q) :
    (∑ a : (ZMod q)ˣ, if z = (a : ZMod q) then (1 : ℝ) else 0) =
      if IsUnit z then 1 else 0 := by
  classical
  by_cases hz : IsUnit z
  · obtain ⟨a, rfl⟩ := hz
    rw [ite_eq_left a.isUnit]
    rw [sum_eq_single a]
    · exact ite_eq_left rfl
    · intro b hb hba
      exact ite_eq_right (fun hh ↦ hba (Units.val_injective hh).symm)
    · simp
  · rw [ite_eq_right hz]
    apply sum_eq_zero
    intro a ha
    apply ite_eq_right
    intro he
    apply hz
    rw [he]
    exact a.isUnit

theorem unitRootMean_eq_unit_count (q : ℕ) [NeZero q] (L R : ℤ) :
    unitRootMean q L R = (q.totient : ℝ)⁻¹ * ∑ u ∈ Ioc L R,
      if IsUnit (u : ZMod q) then 1 else 0 := by
  classical
  unfold unitRootMean rootIntervalCount
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro u hu
  have he (a : (ZMod q)ˣ) : (u ≡ (a.val.val : ℤ) [ZMOD q]) ↔ (u : ZMod q) = (a : ZMod q) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [he]
  exact sum_unit_indicators q _

/-- The literal long ζ column against its reduced-residue average, for every
integer product-window endpoint and every independent short variable. -/
def typeIIntervalDiscrepancy (q c v : ℕ) [NeZero q] (L R : ℤ) : ℝ := by
  classical
  exact ∑ u ∈ Ioc L R,
    ((if (u : ZMod q) * (v : ZMod q) = (c : ZMod q) then 1 else 0) -
      (q.totient : ℝ)⁻¹ * (if IsUnit ((u : ZMod q) * (v : ZMod q)) then 1 else 0))

theorem typeIIntervalDiscrepancy_bound (q c v : ℕ) [NeZero q] (hc : c.Coprime q)
    (L R : ℤ) (hLR : L ≤ R) : |typeIIntervalDiscrepancy q c v L R| ≤ 2 := by
  classical
  have hcu := (ZMod.isUnit_iff_coprime c q).mpr hc
  by_cases hv : v.Coprime q
  · have hvu := (ZMod.isUnit_iff_coprime v q).mpr hv
    have he (u : ℤ) : ((u : ZMod q) * (v : ZMod q) = (c : ZMod q)) ↔
        u ≡ (longInverseResidue q c v : ℤ) [ZMOD q] := by
      rw [int_product_long_residue q c v hc u]
      exact ⟨And.right, fun h ↦ ⟨hv, h⟩⟩
    have hu (u : ℤ) : IsUnit ((u : ZMod q) * (v : ZMod q)) ↔ IsUnit (u : ZMod q) := by
      exact ⟨isUnit_of_mul_isUnit_left, fun h ↦ h.mul hvu⟩
    unfold typeIIntervalDiscrepancy
    simp only [he, hu, sum_sub_distrib, ← mul_sum]
    rw [← unitRootMean_eq_unit_count]
    exact rootIntervalCount_sub_unitMean q _ L R hLR
  · have hnv : ¬IsUnit (v : ZMod q) := fun h ↦ hv ((ZMod.isUnit_iff_coprime v q).mp h)
    have he (u : ℤ) : ¬(u : ZMod q) * (v : ZMod q) = (c : ZMod q) := fun h ↦
      hnv (isUnit_of_mul_isUnit_right (h.symm ▸ hcu))
    have hu (u : ℤ) : ¬IsUnit ((u : ZMod q) * (v : ZMod q)) := fun h ↦ hnv (isUnit_of_mul_isUnit_right h)
    simp only [typeIIntervalDiscrepancy, he, hu, ite_false, mul_zero, sub_self, sum_const_zero, abs_zero]
    norm_num

end

end Erdos287.PairPrimeMoment
