import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Source
import Erdos287.MaassPoincare.MixedFiniteModuli
import Erdos287.MaassPoincare.KloostermanBridge

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

def typeISecondMixedModulus (u v c : ℕ+)
    (hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c)) :
    MaassPoincare.MixedModulus u v :=
  ⟨c, Nat.mul_pos v.pos c.pos, Int.isCoprime_iff_nat_coprime.mpr (by
    simpa only [Int.natAbs_natCast, DIPoisson.cellModulus, PNat.mul_coe] using hu)⟩

theorem typeISecondMixedKloosterman_eq (u v c : ℕ+)
    (hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c)) (w h : ℤ) :
    MaassPoincare.mixedKloostermanSum (typeISecondMixedModulus u v c hu) w h =
      Kloosterman.sum (DIPoisson.cellModulus v c)
        (h : ZMod (DIPoisson.cellModulus v c))
        ((w : ZMod (DIPoisson.cellModulus v c)) *
          (u : ZMod (DIPoisson.cellModulus v c))⁻¹) := by
  unfold MaassPoincare.mixedKloostermanSum
  rw [MaassPoincare.kloostermanSum_eq_project]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ← ZMod.inv_coe_unit, ZMod.coe_unitOfIsCoprime]
  rfl

/-- The complete c source in the arithmetic normalization of the mixed cusp formula. -/
def typeISecondMixedFrequency (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (w h : ℤ) : ℂ :=
  if hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
    g ((c : ℝ) / C) * ((D / (DIPoisson.cellModulus v c : ℝ)) •
      ((𝓕 ψ) ((D / (DIPoisson.cellModulus v c : ℝ)) * h) *
        MaassPoincare.mixedKloostermanSum (typeISecondMixedModulus u v c hu) w h))
  else 0

theorem typeISecondMixedFrequency_eq (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (u v c : ℕ+) (w h : ℤ) :
    typeISecondMixedFrequency ψ g D C u v c w h = DIPoisson.cellFrequency ψ g D C u v c w h := by
  classical
  unfold typeISecondMixedFrequency DIPoisson.cellFrequency
  split_ifs with hu
  · rw [typeISecondMixedKloosterman_eq]
  · rfl

theorem typeISecondSource_mixed_poisson (ψ g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (u : ℕ+) (V : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℤ → ℂ) :
    typeISecondSource ψ g D C u V W Cs B = ∑' h : ℤ,
      ∑ v ∈ V, ∑ w ∈ W, B v w * ∑ c ∈ Cs, typeISecondMixedFrequency ψ g D C u v c w h := by
  rw [typeISecondSource_poisson ψ g hD]
  apply tsum_congr
  intro h
  simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product, sum_singleton,
    typeISecondMixedFrequency_eq, mul_sum]

end

end Erdos287.PairPrimeMoment
