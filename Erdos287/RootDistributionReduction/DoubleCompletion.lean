import Erdos287.RootDistributionReduction.SingleRootPoisson
import Mathlib.Analysis.Fourier.ZMod

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

local instance lcmNeZero (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] : NeZero (Nat.lcm q₁ q₂) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩

def shortResidueProfile (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) (x : ZMod q) : ℂ := by
  classical
  exact ∑ v ∈ V, if x = (v : ZMod q) then β v else 0

def shortFourierCoefficient (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] (m : ZMod q) : ℂ :=
  ∑ v ∈ V, β v * ZMod.stdAddChar (-m * (v : ZMod q))

theorem dft_shortResidueProfile (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] (m : ZMod q) :
    ZMod.dft (shortResidueProfile V β q) m = shortFourierCoefficient V β q m := by
  classical
  simp only [ZMod.dft_apply, shortResidueProfile, shortFourierCoefficient, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  rw [sum_eq_single (v : ZMod q)]
  · simp only [ite_true, mul_comm, neg_mul, mul_neg]
  · intro x hx hne
    rw [ite_eq_right hne, mul_zero]
  · simp

theorem shortResidueProfile_fourier (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] (x : ZMod q) :
    shortResidueProfile V β q x = (q : ℂ)⁻¹ * ∑ m : ZMod q,
      ZMod.stdAddChar (m * x) * shortFourierCoefficient V β q m := by
  have h := congrFun (ZMod.dft.symm_apply_apply (shortResidueProfile V β q)) x
  simpa only [ZMod.invDFT_apply, smul_eq_mul, dft_shortResidueProfile] using h.symm

theorem stdAddChar_reduction (q Q : ℕ) [NeZero q] [NeZero Q] (hqQ : q ∣ Q) (a : ℤ) (z : ZMod Q) :
    ZMod.stdAddChar ((a : ZMod q) * (ZMod.castHom hqQ (ZMod q)) z) =
      ZMod.stdAddChar (((Q / q : ℕ) : ZMod Q) * (a : ZMod Q) * z) := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective z
  have hleft : (a : ZMod q) * (ZMod.castHom hqQ (ZMod q)) (b : ZMod Q) = ((a * b : ℤ) : ZMod q) := by simp
  have hright : ((Q / q : ℕ) : ZMod Q) * (a : ZMod Q) * (b : ZMod Q) =
      (((Q / q : ℕ) : ℤ) * a * b : ℤ) := by simp only [Int.cast_mul, Int.cast_natCast]
  rw [hleft, hright, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hdiv : (Q : ℂ) = ((Q / q : ℕ) : ℂ) * q := by exact_mod_cast (Nat.div_mul_cancel hqQ).symm
  simp only [Int.cast_mul, Int.cast_natCast]
  field_simp
  rw [hdiv]
  ring

/-- Both independent short columns after completing their literal residue profiles.
The second column is conjugated before taking its Fourier coefficient. -/
def completedRootPair (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ c₂ : ℕ)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) : ℂ :=
  let L := Nat.lcm q₁ q₂
  ∑ u : (ZMod L)ˣ, ZMod.stdAddChar ((h : ZMod L) * (u : ZMod L)) *
    shortResidueProfile V₁ β₁ q₁ ((c₁ : ZMod q₁) *
      (ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) (↑u⁻¹ : ZMod L)) *
    shortResidueProfile V₂ (fun v ↦ star (β₂ v)) q₂ ((c₂ : ZMod q₂) *
      (ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) (↑u⁻¹ : ZMod L))

def completedRootPairFrequency (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (m₁ : ZMod q₁) (m₂ : ZMod q₂) : ℤ :=
  (Nat.lcm q₁ q₂ / q₁ : ℕ) * (m₁.val : ℤ) * c₁ +
    (Nat.lcm q₁ q₂ / q₂ : ℕ) * (m₂.val : ℤ) * c₂

/-- The standard nonnegative representative used by the actual trace formula. -/
def completedRootPairReducedFrequency (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (m₁ : ZMod q₁) (m₂ : ZMod q₂) : ℤ :=
  ((completedRootPairFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂)).val : ℤ)

theorem completedRootPairReducedFrequency_nonneg (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (m₁ : ZMod q₁) (m₂ : ZMod q₂) : 0 ≤ completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ := by
  unfold completedRootPairReducedFrequency
  positivity

theorem completedRootPairReducedFrequency_lt (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (m₁ : ZMod q₁) (m₂ : ZMod q₂) :
    completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ < (Nat.lcm q₁ q₂ : ℤ) := by
  unfold completedRootPairReducedFrequency
  exact_mod_cast ZMod.val_lt (completedRootPairFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂))

theorem completedRootPairFrequency_sum_eq_reduced (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (h : ℤ) (m₁ : ZMod q₁) (m₂ : ZMod q₂) :
    Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
      (completedRootPairFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂)) =
    Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
      (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂)) := by
  simp only [completedRootPairReducedFrequency, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem double_fourier_exchange {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (A : U → ℂ) (B : U → X → ℂ) (D : U → Y → ℂ) (b : X → ℂ) (d : Y → ℂ) (r s : ℂ) :
    (∑ u, A u * (r * ∑ x, B u x * b x) * (s * ∑ y, D u y * d y)) =
      r * s * ∑ x, ∑ y, b x * d y * ∑ u, A u * B u x * D u y := by
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro u hu
  ring

/-- The exact complete Kloosterman geometry, with the full lcm modulus. -/
theorem completedRootPair_eq_kloosterman (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ c₂ : ℕ)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    completedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h =
      (q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ m₁ : ZMod q₁, ∑ m₂ : ZMod q₂,
        shortFourierCoefficient V₁ β₁ q₁ m₁ * shortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ m₂ *
          Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
            (completedRootPairFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂)) := by
  classical
  let L := Nat.lcm q₁ q₂
  letI : NeZero L := ⟨(Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))⟩
  unfold completedRootPair
  simp_rw [shortResidueProfile_fourier]
  rw [double_fourier_exchange]
  congr 1
  apply sum_congr rfl
  intro m₁ hm₁
  apply sum_congr rfl
  intro m₂ hm₂
  congr 1
  rw [Kloosterman.sum]
  apply sum_congr (by ext u; simp)
  intro u hu
  have h₁ := stdAddChar_reduction q₁ L (Nat.dvd_lcm_left q₁ q₂) ((m₁.val : ℤ) * c₁) (↑u⁻¹ : ZMod L)
  have h₂ := stdAddChar_reduction q₂ L (Nat.dvd_lcm_right q₁ q₂) ((m₂.val : ℤ) * c₂) (↑u⁻¹ : ZMod L)
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at h₁ h₂
  rw [← mul_assoc m₁, ← mul_assoc m₂, h₁, h₂]
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [completedRootPairFrequency, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    L]
  ring

end

end Erdos287.PairPrimeMoment
