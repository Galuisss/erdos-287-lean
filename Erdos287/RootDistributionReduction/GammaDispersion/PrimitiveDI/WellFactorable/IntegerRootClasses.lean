import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CorrectionPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ReciprocalRoot

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem integer_root_mul_class (D d : ℕ) (hd : d ∣ D) (C a : ℤ) (n : ℕ)
    (hC : (D : ℤ) ∣ C * n - a) : (C : ZMod d) * (n : ZMod d) = (a : ZMod d) := by
  have hd' : (d : ℤ) ∣ (D : ℤ) := by exact_mod_cast hd
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (C * n - a) d).mpr (hd'.trans hC)
  push_cast at he
  exact sub_eq_zero.mp he

theorem integer_common_root_class (r₁ r₂ s n₁ n₂ : ℕ) (hrr : r₁.Coprime r₂)
    (hn₁ : IsUnit (n₁ : ZMod (r₁ * s))) (hn₂ : IsUnit (n₂ : ZMod (r₂ * s)))
    (C c a : ℤ)
    (hC₁ : (C : ZMod (r₁ * s)) * (n₁ : ZMod (r₁ * s)) = (a : ZMod (r₁ * s)))
    (hc₁ : (c : ZMod (r₁ * s)) * (n₁ : ZMod (r₁ * s)) = (a : ZMod (r₁ * s)))
    (hC₂ : (C : ZMod (r₂ * s)) * (n₂ : ZMod (r₂ * s)) = (a : ZMod (r₂ * s)))
    (hc₂ : (c : ZMod (r₂ * s)) * (n₂ : ZMod (r₂ * s)) = (a : ZMod (r₂ * s))) :
    (C : ZMod (r₁ * r₂ * s)) = (c : ZMod (r₁ * r₂ * s)) := by
  have he₁ : (C : ZMod (r₁ * s)) = (c : ZMod (r₁ * s)) := by
    apply hn₁.mul_left_cancel
    simpa only [mul_comm] using hC₁.trans hc₁.symm
  have he₂ : (C : ZMod (r₂ * s)) = (c : ZMod (r₂ * s)) := by
    apply hn₂.mul_left_cancel
    simpa only [mul_comm] using hC₂.trans hc₂.symm
  have hd := Int.coe_lcm_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he₁)
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he₂)
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  simpa only [Int.lcm_natCast_natCast, Nat.lcm_mul_right, hrr.lcm_eq_mul] using hd

theorem integerChar_modulus_eq (L Q : ℕ) [NeZero L] [NeZero Q] (hL : L = Q) (z : ℤ) :
    ZMod.stdAddChar (z : ZMod L) = ZMod.stdAddChar (z : ZMod Q) := by
  subst Q
  rfl

def sharedWFReferenceRoot (a t : ℤ) (Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ) : ℤ :=
  sharedCRTReciprocalRoot a t Δ (q₁ * r₁) s n₁
    ((Δ * (q₁ * r₁) * n₂).gcdA ((q₂ * r₂) * n₁))

theorem sharedWFReferenceRoot_left (a t : ℤ) (Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ)
    (ht : (n₁ : ℤ) - n₂ = (s : ℤ) * t)
    (hcop : (Δ * (q₁ * r₁) * n₂).Coprime ((q₂ * r₂) * n₁)) :
    ((Δ * (q₁ * r₁) * s : ℕ) : ℤ) ∣ sharedWFReferenceRoot a t Δ q₁ q₂ r₁ r₂ s n₁ n₂ * n₁ - a :=
  sharedCRTReciprocalRoot_left_class a t Δ (q₁ * r₁) (q₂ * r₂) s n₁ n₂ _ ht
    (sharedCRTCanonicalInverse_relation Δ (q₁ * r₁) (q₂ * r₂) n₁ n₂ hcop)

theorem sharedWFReferenceRoot_right (a t : ℤ) (Δ q₁ q₂ r₁ r₂ s n₁ n₂ : ℕ)
    (hn₁ : 0 < n₁) (ht : (n₁ : ℤ) - n₂ = (s : ℤ) * t)
    (hcop : (Δ * (q₁ * r₁) * n₂).Coprime ((q₂ * r₂) * n₁)) :
    (((q₂ * r₂) * s : ℕ) : ℤ) ∣ sharedWFReferenceRoot a t Δ q₁ q₂ r₁ r₂ s n₁ n₂ * n₂ - a :=
  sharedCRTReciprocalRoot_right_class a t Δ (q₁ * r₁) (q₂ * r₂) s n₁ n₂ _ hn₁ ht
    (sharedCRTCanonicalInverse_relation Δ (q₁ * r₁) (q₂ * r₂) n₁ n₂ hcop)

end

end Erdos287.PairPrimeMoment
