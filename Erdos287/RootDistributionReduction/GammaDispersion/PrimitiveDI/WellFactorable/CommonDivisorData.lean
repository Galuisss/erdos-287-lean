import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorAux
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorLift
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CoprimeData

namespace Erdos287.PairPrimeMoment

theorem SharedWFCoprimeData.expand_aux {Δ q₁ q₂ r₁ r₂ s dL dR : ℕ}
    (S : SharedWFCoprimeData Δ q₁ q₂ r₁ r₂ s)
    (hL : dL.Coprime (Δ * (q₁ * (q₂ * (r₁ * r₂ * s)))))
    (hR : dR.Coprime (Δ * (q₁ * (q₂ * (r₁ * r₂ * s))))) (hLR : dL.Coprime dR) :
    SharedWFCoprimeData Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s := by
  rcases S with ⟨hΔ, hq₁, hq₂, hrr⟩
  have hL' := hL.symm
  have hR' := hR.symm
  have hRL := hLR.symm
  constructor <;>
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right] at * <;> tauto

theorem sharedCommonExpanded_inverse_coprime (Δ q₁ q₂ r₁ r₂ m n dL dR : ℕ)
    (hcop : (Δ * (q₁ * r₁) * n).Coprime ((q₂ * r₂) * m))
    (hL : dL.Coprime (Δ * (q₁ * (q₂ * (r₁ * r₂)))))
    (hR : dR.Coprime (Δ * (q₁ * (q₂ * (r₁ * r₂)))))
    (hLR : dL.Coprime dR) (hLn : dL.Coprime n) (hRm : dR.Coprime m) :
    (Δ * ((q₁ * dR) * r₁) * n).Coprime (((q₂ * dL) * r₂) * m) := by
  have hL' := hL.symm
  have hR' := hR.symm
  have hRL := hLR.symm
  have hnL := hLn.symm
  have hmR := hRm.symm
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right] at *
  tauto

theorem sharedCommonExpanded_fullRootSpec (Δ q₁ q₂ r₁ r₂ s m n d dL dR : ℕ)
    [NeZero q₁] [NeZero q₂]
    (S : SharedWFCoprimeData Δ q₁ q₂ r₁ r₂ s) (hd : d = dL * dR)
    (hL : dL.Coprime (Δ * (q₁ * (q₂ * (r₁ * r₂ * s)))))
    (hR : dR.Coprime (Δ * (q₁ * (q₂ * (r₁ * r₂ * s)))))
    (hLR : dL.Coprime dR) (hLn : dL.Coprime n) (hRm : dR.Coprime m)
    (C a b₁ b₂ m₀ t : ℤ) (hgap : (m : ℤ) - n = (s : ℤ) * t)
    (hcop : (Δ * (q₁ * r₁) * n).Coprime ((q₂ * r₂) * m))
    (hmain₁ : (C : ZMod (r₁ * s)) * ((d * m : ℕ) : ZMod (r₁ * s)) = (a : ZMod (r₁ * s)))
    (hmain₂ : (C : ZMod (r₂ * s)) * ((d * n : ℕ) : ZMod (r₂ * s)) = (a : ZMod (r₂ * s)))
    (haux₁ : (C : ZMod q₁) * ((d * m : ℕ) : ZMod q₁) = (b₁ : ZMod q₁))
    (haux₂ : (C : ZMod q₂) * ((d * n : ℕ) : ZMod q₂) = (b₂ : ZMod q₂))
    (hbase : (C : ZMod Δ) = (m₀ : ZMod Δ))
    (hnmain₁ : IsUnit (m : ZMod (r₁ * s))) (hnmain₂ : IsUnit (n : ZMod (r₂ * s)))
    (hnaux₁ : m.Coprime q₁) (hnaux₂ : n.Coprime q₂) (hnbase : IsUnit (m : ZMod Δ)) :
    SharedWFFullRootSpec Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n
      ((d : ℤ) * C) a (sharedAuxZeroLift q₁ dR b₁) (sharedAuxZeroLift q₂ dL b₂) ((d : ℤ) * m₀) t := by
  have Se := S.expand_aux hL hR hLR
  have hue := Se.unit_data m n (hnaux₁.mul_right hRm.symm) (hnaux₂.mul_right hLn.symm)
  have hqR : q₁.Coprime dR := by
    exact ((hR.of_dvd_right ((dvd_mul_right q₁ _).trans (dvd_mul_left _ Δ))).symm)
  have hqL : q₂.Coprime dL := by
    exact ((hL.of_dvd_right ((dvd_mul_right q₂ _).trans
      ((dvd_mul_left _ q₁).trans (dvd_mul_left _ Δ)))).symm)
  have hL₀ : dL.Coprime (Δ * (q₁ * (q₂ * (r₁ * r₂)))) := by
    apply hL.of_dvd_right
    refine ⟨s, ?_⟩
    ring
  have hR₀ : dR.Coprime (Δ * (q₁ * (q₂ * (r₁ * r₂)))) := by
    apply hR.of_dvd_right
    refine ⟨s, ?_⟩
    ring
  refine ⟨Se.fixed, Se.left, Se.right, Se.long, hgap,
    sharedCommonExpanded_inverse_coprime Δ q₁ q₂ r₁ r₂ m n dL dR hcop hL₀ hR₀ hLR hLn hRm,
    ?_, ?_, ?_, ?_, ?_, hnmain₁, hnmain₂, hue.left, hue.right, hue.base, hnbase⟩
  · simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using hmain₁
  · simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using hmain₂
  · have hh : (((dL : ℤ) * C : ℤ) : ZMod q₁) * ((dR * m : ℕ) : ZMod q₁) = (b₁ : ZMod q₁) := by
      simpa only [hd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using haux₁
    have he := sharedAuxZeroLift_root q₁ dR hqR ((dL : ℤ) * C) b₁ m hh
    simpa only [hd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using he
  · have hh : (((dR : ℤ) * C : ℤ) : ZMod q₂) * ((dL * n : ℕ) : ZMod q₂) = (b₂ : ZMod q₂) := by
      simpa only [hd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using haux₂
    have he := sharedAuxZeroLift_root q₂ dL hqL ((dR : ℤ) * C) b₂ n hh
    simpa only [hd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using he
  · simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (fun x : ZMod Δ ↦ (d : ZMod Δ) * x) hbase

end Erdos287.PairPrimeMoment
