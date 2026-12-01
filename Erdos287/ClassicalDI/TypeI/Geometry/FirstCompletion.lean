import Erdos287.ClassicalDI.TypeI.Geometry.PairCutoff
import Erdos287.ClassicalDI.TypeI.Geometry.AuxWindow

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem firstCompletion_exponent {θ ξ ρ m : ℝ} (h : Payment.TypeIRegion θ ξ ρ m) :
    θ + max 0 (θ + ξ - m) + 3 * typeISmoothingExponent + 6 * DITail.omega ≤ ρ := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hm, hρ0, hρ1⟩
  by_cases ht : 0 ≤ θ + ξ - m
  · rw [max_eq_right ht]
    dsimp [σ, δ, τ, b, Payment.dyadicSlack, typeISmoothingExponent, DITail.omega] at *
    linarith
  · rw [max_eq_left (le_of_lt (lt_of_not_ge ht))]
    dsimp [σ, δ, τ, b, Payment.dyadicSlack, typeISmoothingExponent, DITail.omega] at *
    linarith

def firstAuxModulusCap {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (auxBlock : ℕ) : ℝ :=
  2 * ((A.primeSlopes (e (.inl 0)) : ℝ) * modulus A) * (2 : ℝ) ^ auxBlock

theorem firstAuxModulusCap_bounds {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (auxBlock : ℕ)
    (a : ActualAux A e N hN auxBlock) :
    (firstFixedModulus A e a.val : ℝ) ≤ firstAuxModulusCap A e auxBlock := by
  have hh := a.fixed_modulus_bounds.2
  convert hh using 1 <;> unfold firstAuxModulusCap <;> ring

theorem firstAuxModulusCap_power_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (auxBlock : ℕ) :
    firstAuxModulusCap A e auxBlock ≤ x ^ (dyadicLabelExponent x auxBlock + 2 * DITail.omega) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  have hx0 := zero_lt_one.trans hx1
  have hf : ((A.primeSlopes (e (.inl 0)) : ℝ) * modulus A) ≤ x ^ DITail.omega :=
    (Dispersion.fixed_modulus_le_omega A hD hN _).trans
      (Real.rpow_le_rpow hN0.le hNx (by norm_num [DITail.omega]))
  have h2 : (2 : ℝ) ≤ x ^ DITail.omega :=
    (by norm_num : (2 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power (hN.trans hNx))
  unfold firstAuxModulusCap
  rw [← rpow_dyadicLabelExponent hx1 auxBlock]
  calc
    _ ≤ x ^ DITail.omega * x ^ DITail.omega * x ^ dyadicLabelExponent x auxBlock := by gcongr
    _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring

theorem firstCompletion_length {x θ ξ ρ m F d R₀ H₀ : ℝ}
    (hx : 1 < x) (h : Payment.TypeIRegion θ ξ ρ m)
    (hF : 0 ≤ F) (hFcap : F ≤ x ^ (θ + 2 * DITail.omega))
    (hd : 0 < d) (hdcap : d ≤ x ^ typeISmoothingExponent)
    (hR : d * R₀ = x ^ ρ) (hH : 0 ≤ H₀)
    (hHcap : H₀ ≤ x ^ (max 0 (θ + ξ - m) + 2 * typeISmoothingExponent + 4 * DITail.omega)) :
    F * H₀ ≤ R₀ := by
  have hx0 := zero_lt_one.trans hx
  have hh : d * (F * H₀) ≤ x ^ ρ := by
    calc
      _ ≤ x ^ typeISmoothingExponent *
          (x ^ (θ + 2 * DITail.omega) *
            x ^ (max 0 (θ + ξ - m) + 2 * typeISmoothingExponent + 4 * DITail.omega)) :=
        mul_le_mul hdcap (mul_le_mul hFcap hHcap hH (by positivity)) (mul_nonneg hF hH) (by positivity)
      _ = x ^ (θ + max 0 (θ + ξ - m) + 3 * typeISmoothingExponent + 6 * DITail.omega) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (firstCompletion_exponent h)
  rw [← hR] at hh
  exact le_of_mul_le_mul_left hh hd

end
end Erdos287.ClassicalDI.TypeI
