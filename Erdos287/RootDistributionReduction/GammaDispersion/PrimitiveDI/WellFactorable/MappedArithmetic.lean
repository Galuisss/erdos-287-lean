import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedIndex

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical

theorem sharedShort_scaled_aux_level (Δ q a dR k : ℕ) (haΔ : a ∣ Δ) (haq : a ∣ q) :
    Δ * ((q / a) * dR) * k = ((Δ / a) * dR) * (q * k) := by
  calc
    _ = (a * (Δ / a)) * ((q / a) * dR) * k := by rw [Nat.mul_div_cancel' haΔ]
    _ = ((Δ / a) * dR) * ((a * (q / a)) * k) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' haq]

theorem sharedShort_dvd_scaled_quotient (Δ q a : ℕ) (haΔ : a ∣ Δ) (haq : a ∣ q) :
    q ∣ Δ * (q / a) := by
  refine ⟨Δ / a, ?_⟩
  calc
    Δ * (q / a) = (a * (Δ / a)) * (q / a) := by rw [Nat.mul_div_cancel' haΔ]
    _ = (a * (q / a)) * (Δ / a) := by ring
    _ = q * (Δ / a) := by rw [Nat.mul_div_cancel' haq]

def sharedShortMappedClassPeriod (Δ a₁ a₂ dL dR q₁ q₂ : ℕ) : ℕ :=
  if a₁ ∣ q₁ ∧ a₂ ∣ q₂ then Δ * ((q₁ / a₁) * dR) * ((q₂ / a₂) * dL)
    else Nat.lcm q₁ q₂

theorem sharedShortMappedClassPeriod_eq (Δ a₁ a₂ dL dR q₁ q₂ : ℕ)
    (ha₁ : a₁ ∣ q₁) (ha₂ : a₂ ∣ q₂) :
    sharedShortMappedClassPeriod Δ a₁ a₂ dL dR q₁ q₂ =
      Δ * ((q₁ / a₁) * dR) * ((q₂ / a₂) * dL) := ite_eq_left ⟨ha₁, ha₂⟩

theorem sharedShortMappedClassPeriod_lcm_dvd (Δ a₁ a₂ dL dR q₁ q₂ : ℕ)
    (ha₁Δ : a₁ ∣ Δ) (ha₂Δ : a₂ ∣ Δ) :
    Nat.lcm q₁ q₂ ∣ sharedShortMappedClassPeriod Δ a₁ a₂ dL dR q₁ q₂ := by
  unfold sharedShortMappedClassPeriod
  by_cases ha : a₁ ∣ q₁ ∧ a₂ ∣ q₂
  · rw [ite_eq_left ha]
    apply Nat.lcm_dvd
    · have hd := (sharedShort_dvd_scaled_quotient Δ q₁ a₁ ha₁Δ ha.1).trans
        ((dvd_mul_right (Δ * (q₁ / a₁)) dR).trans
          (dvd_mul_right ((Δ * (q₁ / a₁)) * dR) ((q₂ / a₂) * dL)))
      simpa only [mul_assoc] using hd
    · have hd := (sharedShort_dvd_scaled_quotient Δ q₂ a₂ ha₂Δ ha.2).trans
        (dvd_mul_right (Δ * (q₂ / a₂)) (((q₁ / a₁) * dR) * dL))
      convert hd using 1 <;> ring
  · simpa only [ite_eq_right ha] using dvd_refl (Nat.lcm q₁ q₂)

theorem sharedShortMappedClassPeriod_pos (Δ a₁ a₂ dL dR q₁ q₂ : ℕ)
    (hΔ : 0 < Δ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hdL : 0 < dL) (hdR : 0 < dR)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    0 < sharedShortMappedClassPeriod Δ a₁ a₂ dL dR q₁ q₂ := by
  unfold sharedShortMappedClassPeriod
  split_ifs with ha
  · exact Nat.mul_pos (Nat.mul_pos hΔ (Nat.mul_pos
      (Nat.div_pos (Nat.le_of_dvd hq₁ ha.1) ha₁) hdR))
      (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hq₂ ha.2) ha₂) hdL)
  · exact Nat.lcm_pos hq₁ hq₂

theorem sharedShortMappedIndex_original_aux (Δ a₁ a₂ dL dR q₁ q₂ k : ℕ)
    (hΔ : 0 < Δ) (ha₁ : 0 < a₁) (hdL : 0 < dL) (hdR : 0 < dR)
    (ha₁Δ : a₁ ∣ Δ) (ha₁q : a₁ ∣ q₁) (ha₂q : a₂ ∣ q₂) (w : ℤ) :
    sharedShortMappedIndex ((Δ / a₁) * dR) dL a₂
      (Δ * ((q₁ / a₁) * dR) * k, (q₂ / a₂) * dL, w) = (q₂, q₁ * k, w) := by
  have hscale : 0 < (Δ / a₁) * dR := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hΔ ha₁Δ) ha₁) hdR
  have hv : ((q₂ / a₂) * dL) / dL * a₂ = q₂ := by
    rw [Nat.mul_comm (q₂ / a₂) dL, Nat.mul_div_cancel_left _ hdL, Nat.div_mul_cancel ha₂q]
  unfold sharedShortMappedIndex
  rw [sharedShort_scaled_aux_level Δ q₁ a₁ dR k ha₁Δ ha₁q,
    Nat.mul_div_cancel_left _ hscale, hv]

end
end Erdos287.PairPrimeMoment
