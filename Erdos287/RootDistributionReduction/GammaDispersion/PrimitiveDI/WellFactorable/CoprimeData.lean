import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Normalizer

namespace Erdos287.PairPrimeMoment

structure SharedWFCoprimeData (Δ q₁ q₂ r₁ r₂ s : ℕ) : Prop where
  fixed : Δ.Coprime (q₁ * (q₂ * (r₁ * r₂ * s)))
  left : q₁.Coprime (q₂ * (r₁ * r₂ * s))
  right : q₂.Coprime (r₁ * r₂ * s)
  long : r₁.Coprime r₂

theorem sharedWFCoprimeData_of_factors (Δ q₁ q₂ r₁ r₂ s : ℕ)
    (hUV : (q₁ * r₁).Coprime (q₂ * r₂)) (hU : (q₁ * r₁).Coprime Δ) (hV : (q₂ * r₂).Coprime Δ)
    (hown₁ : q₁.Coprime r₁) (hown₂ : q₂.Coprime r₂)
    (hΔs : Δ.Coprime s) (hqs₁ : q₁.Coprime s) (hqs₂ : q₂.Coprime s) :
    SharedWFCoprimeData Δ q₁ q₂ r₁ r₂ s := by
  have hΔq₁ := (hU.of_dvd_left (dvd_mul_right q₁ r₁)).symm
  have hΔr₁ := (hU.of_dvd_left (dvd_mul_left r₁ q₁)).symm
  have hΔq₂ := (hV.of_dvd_left (dvd_mul_right q₂ r₂)).symm
  have hΔr₂ := (hV.of_dvd_left (dvd_mul_left r₂ q₂)).symm
  have hq₁V := hUV.of_dvd_left (dvd_mul_right q₁ r₁)
  have hq₁q₂ := hq₁V.of_dvd_right (dvd_mul_right q₂ r₂)
  have hq₁r₂ := hq₁V.of_dvd_right (dvd_mul_left r₂ q₂)
  have hq₂r₁ := (hUV.symm.of_dvd_left (dvd_mul_right q₂ r₂)).of_dvd_right (dvd_mul_left r₁ q₁)
  exact ⟨hΔq₁.mul_right (hΔq₂.mul_right ((hΔr₁.mul_right hΔr₂).mul_right hΔs)),
    hq₁q₂.mul_right ((hown₁.mul_right hq₁r₂).mul_right hqs₁),
    (hq₂r₁.mul_right hown₂).mul_right hqs₂,
    (hUV.of_dvd_left (dvd_mul_left r₁ q₁)).of_dvd_right (dvd_mul_left r₂ q₂)⟩

structure SharedWFUnitData (Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ) : Prop where
  left : IsUnit (((Δ * q₂ * (r₁ * r₂ * s) * n₁ : ℕ) : ZMod q₁))
  right : IsUnit (((Δ * q₁ * (r₁ * r₂ * s) * n₂ : ℕ) : ZMod q₂))
  base : IsUnit (((q₁ * q₂ * (r₁ * r₂ * s) : ℕ) : ZMod Δ))

theorem SharedWFCoprimeData.unit_data {Δ q₁ q₂ r₁ r₂ s : ℕ}
    (S : SharedWFCoprimeData Δ q₁ q₂ r₁ r₂ s) (n₁ n₂ : ℕ)
    (hn₁ : n₁.Coprime q₁) (hn₂ : n₂.Coprime q₂) :
    SharedWFUnitData Δ q₁ q₂ r₁ r₂ s n₁ n₂ := by
  have hq₁Δ := (S.fixed.of_dvd_right (dvd_mul_right q₁ _)).symm
  have hq₂Δ := (S.fixed.of_dvd_right
    ((dvd_mul_right q₂ (r₁ * r₂ * s)).trans (dvd_mul_left (q₂ * (r₁ * r₂ * s)) q₁))).symm
  have hq₂q₁ := (S.left.of_dvd_right (dvd_mul_right q₂ (r₁ * r₂ * s))).symm
  refine ⟨(ZMod.isUnit_iff_coprime _ _).mpr ?_, (ZMod.isUnit_iff_coprime _ _).mpr ?_,
    (ZMod.isUnit_iff_coprime _ _).mpr ?_⟩
  · simpa only [Nat.mul_assoc] using ((hq₁Δ.mul_right S.left).mul_right hn₁.symm).symm
  · simpa only [Nat.mul_assoc] using
      ((hq₂Δ.mul_right (hq₂q₁.mul_right S.right)).mul_right hn₂.symm).symm
  · simpa only [Nat.mul_assoc] using S.fixed.symm

end Erdos287.PairPrimeMoment
