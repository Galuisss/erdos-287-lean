import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondZero.Scalar
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Native
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Coefficient

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem secondZero_native_moduli_bounds (d R₀ : ℕ) (R H : Finset ℕ)
    (hR : R ⊆ Ico R₀ (2 * R₀)) (F : ℕ) [NeZero F] (α β : ZMod F)
    (v : ℕ+) (hv : v ∈ typeISecondNativeModuli d R H F α β) :
    (d : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 ≤ (v : ℝ) ∧
      (v : ℝ) ≤ 4 * ((d : ℝ) ^ 2 * (R₀ : ℝ) ^ 2) := by
  have hv' : (v : ℕ) ∈ (typeIFirstRowCarrier R H F α β ×ˢ
      typeIFirstRowCarrier R H F α β).image (typeIFirstNativeModulus d) :=
    mem_subtype.mp hv
  obtain ⟨p, hp, he⟩ := mem_image.mp hv'
  have h₁ := mem_Ico.mp (hR (mem_product.mp (mem_filter.mp (mem_product.mp hp).1).1).1)
  have h₂ := mem_Ico.mp (hR (mem_product.mp (mem_filter.mp (mem_product.mp hp).2).1).1)
  have hlo : d ^ 2 * R₀ ^ 2 ≤ typeIFirstNativeModulus d p := by
    calc
      _ = d ^ 2 * R₀ * R₀ := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁.1) h₂.1
  have hhi : typeIFirstNativeModulus d p ≤ 4 * (d ^ 2 * R₀ ^ 2) := by
    calc
      _ ≤ d ^ 2 * (2 * R₀) * (2 * R₀) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁.2.le) h₂.2.le
      _ = _ := by ring
  rw [he] at hlo hhi
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

theorem secondZero_native_frequency_bound (A : ℤ) (R₀ H₀ : ℕ) (R H : Finset ℕ)
    (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (F : ℕ) [NeZero F] (α β : ZMod F) (w : ℤ)
    (hw : w ∈ typeISecondNativeFrequencies A R H F α β) :
    (w.natAbs : ℝ) ≤ 4 * (A.natAbs : ℝ) * R₀ * H₀ := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  have hp₁ := mem_product.mp (mem_filter.mp (mem_product.mp hp).1).1
  have hp₂ := mem_product.mp (mem_filter.mp (mem_product.mp hp).2).1
  have hr₁ := (mem_Ico.mp (hR hp₁.1)).2.le
  have hr₂ := (mem_Ico.mp (hR hp₂.1)).2.le
  have hh₁ := (mem_Ico.mp (hH hp₁.2)).2.le
  have hh₂ := (mem_Ico.mp (hH hp₂.2)).2.le
  have hz₁ : p.1.2 * p.2.1 ≤ 4 * R₀ * H₀ :=
    (Nat.mul_le_mul hh₁ hr₂).trans_eq (by ring)
  have hz₂ : p.2.2 * p.1.1 ≤ 4 * R₀ * H₀ :=
    (Nat.mul_le_mul hh₂ hr₁).trans_eq (by ring)
  have hdiff : ((p.1.2 : ℤ) * p.2.1 - (p.2.2 : ℤ) * p.1.1).natAbs ≤ 4 * R₀ * H₀ := by
    have hz₁' : (p.1.2 : ℤ) * p.2.1 ≤ (4 * R₀ * H₀ : ℕ) := by exact_mod_cast hz₁
    have hz₂' : (p.2.2 : ℤ) * p.1.1 ≤ (4 * R₀ * H₀ : ℕ) := by exact_mod_cast hz₂
    have hh : |(p.1.2 : ℤ) * p.2.1 - (p.2.2 : ℤ) * p.1.1| ≤ (4 * R₀ * H₀ : ℕ) :=
      abs_sub_le_iff.mpr ⟨by nlinarith, by nlinarith⟩
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hbound := Nat.mul_le_mul_left A.natAbs hdiff
  rw [← Int.natAbs_mul] at hbound
  have hh : ((typeIFirstNativeFrequency A p).natAbs : ℝ) ≤
      (A.natAbs : ℝ) * (4 * R₀ * H₀) := by
    dsimp only [typeIFirstNativeFrequency]
    exact_mod_cast hbound
  exact hh.trans_eq (by ring)

theorem secondZero_native_energy_le (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    (V : Finset ℕ+) (W : Finset ℤ) (hW : ∀ w ∈ W, w ≠ 0) :
    (∑ v ∈ V, ∑ w ∈ W, ‖typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w‖ ^ 2) ≤
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ
        (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
          typeIFirstRowCarrier R H F α β) A) A := by
  have hh := typeIFirstNativeB_nondiagonal_box_le f d R₀ H₀ ξ R H F α β A
    (V.image (fun v : ℕ+ => (v : ℕ))) W hW
  rw [sum_image (g := fun v : ℕ+ => (v : ℕ))
    (fun _ _ _ _ he => Subtype.ext he)] at hh
  exact hh

/-- Zero-frequency payment for the literal native coefficient and its original
    modulus/frequency image carriers. -/
theorem secondZero_native_norm_sq_le (r : ℕ) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (f : ArithmeticFunction ℂ) (d R₀ H₀ : ℕ) (hd : 0 < d) (hR₀ : 0 < R₀)
    (hH₀ : 0 < H₀) (ξ : ℝ) (R H : Finset ℕ)
    (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (hA : A ≠ 0)
    (u : ℕ+) (Cs : Finset ℕ+) :
    ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r) D C {u}
      (typeISecondNativeModuli d R H F α β) ((typeISecondNativeFrequencies A R H F α β).erase 0)
      Cs (fun _ v w => typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w) 0‖ ^ 2 ≤
      80000 * D ^ 2 * (4 * (A.natAbs : ℝ) * R₀ * H₀) *
        (1 + Real.log (4 * (A.natAbs : ℝ) * R₀ * H₀)) ^ 3 *
        (1 + Real.log (4 * ((d : ℝ) ^ 2 * (R₀ : ℝ) ^ 2))) ^ 3 *
        typeIFirstCoefficientEnergy f d R₀ H₀ ξ
          (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
            typeIFirstRowCarrier R H F α β) A) A := by
  have hV : 1 ≤ (d : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.mul_pos (pow_pos hd _) (pow_pos hR₀ _)))
  have hW : 1 ≤ 4 * (A.natAbs : ℝ) * R₀ * H₀ := by
    have ha : 0 < A.natAbs := Int.natAbs_pos.mpr hA
    exact_mod_cast (Nat.succ_le_iff.mpr (by positivity : 0 < 4 * A.natAbs * R₀ * H₀))
  have hz : ∀ w ∈ (typeISecondNativeFrequencies A R H F α β).erase 0, w ≠ 0 :=
    fun w hw => (mem_erase.mp hw).1
  apply (secondZero_block_norm_sq_le r hD hC hV hW u _ _ Cs
    (secondZero_native_moduli_bounds d R₀ R H hR F α β) hz
    (fun w hw => secondZero_native_frequency_bound A R₀ H₀ R H hR hH F α β w
      (mem_erase.mp hw).2) (fun v w => typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w)).trans
  exact mul_le_mul_of_nonneg_left
    (secondZero_native_energy_le f d R₀ H₀ ξ R H F α β A _ _ hz) (by
      have hl₁ : 0 ≤ Real.log (4 * (A.natAbs : ℝ) * R₀ * H₀) := Real.log_nonneg hW
      have hl₂ : 0 ≤ Real.log (4 * ((d : ℝ) ^ 2 * (R₀ : ℝ) ^ 2)) :=
        Real.log_nonneg (by linarith)
      positivity)

end
end Erdos287.PairPrimeMoment
