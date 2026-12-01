import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Normalizer

namespace Erdos287.PairPrimeMoment

noncomputable section

def sharedCRTNumerator (a t : ℤ) (Δ U s : ℕ) (u : ℤ) : ℤ :=
  a + a * t * ((Δ * U * s : ℕ) : ℤ) * u

def sharedCRTReciprocalRoot (a t : ℤ) (Δ U s n₁ : ℕ) (u : ℤ) : ℤ :=
  sharedCRTNumerator a t Δ U s u / (n₁ : ℤ)

theorem sharedCRTCanonicalInverse_relation (Δ U V n₁ n₂ : ℕ)
    (hcop : (Δ * U * n₂).Coprime (V * n₁)) :
    ((V * n₁ : ℕ) : ℤ) ∣ ((Δ * U * n₂ : ℕ) : ℤ) * (Δ * U * n₂).gcdA (V * n₁) - 1 := by
  have hbez : ((Δ * U * n₂ : ℕ) : ℤ) * (Δ * U * n₂).gcdA (V * n₁) +
      ((V * n₁ : ℕ) : ℤ) * (Δ * U * n₂).gcdB (V * n₁) = 1 := by
    have he := Nat.gcd_eq_gcd_ab (Δ * U * n₂) (V * n₁)
    rw [hcop.gcd_eq_one] at he
    exact_mod_cast he.symm
  refine ⟨-(Δ * U * n₂).gcdB (V * n₁), ?_⟩
  linear_combination hbez

theorem sharedCRTNumerator_dvd (a t : ℤ) (Δ U V s n₁ n₂ : ℕ) (u : ℤ)
    (ht : (n₁ : ℤ) - n₂ = (s : ℤ) * t)
    (hu : ((V * n₁ : ℕ) : ℤ) ∣ ((Δ * U * n₂ : ℕ) : ℤ) * u - 1) :
    (n₁ : ℤ) ∣ sharedCRTNumerator a t Δ U s u := by
  obtain ⟨k, hk⟩ := hu
  refine ⟨a * ((Δ * U : ℕ) : ℤ) * u - a * V * k, ?_⟩
  dsimp only [sharedCRTNumerator]
  push_cast at hk ⊢
  linear_combination -a * (Δ : ℤ) * U * u * ht - a * hk

theorem sharedCRTReciprocalRoot_mul_left (a t : ℤ) (Δ U V s n₁ n₂ : ℕ) (u : ℤ)
    (ht : (n₁ : ℤ) - n₂ = (s : ℤ) * t)
    (hu : ((V * n₁ : ℕ) : ℤ) ∣ ((Δ * U * n₂ : ℕ) : ℤ) * u - 1) :
    sharedCRTReciprocalRoot a t Δ U s n₁ u * (n₁ : ℤ) = sharedCRTNumerator a t Δ U s u := by
  exact Int.ediv_mul_cancel (sharedCRTNumerator_dvd a t Δ U V s n₁ n₂ u ht hu)

theorem sharedCRTReciprocalRoot_left_class (a t : ℤ) (Δ U V s n₁ n₂ : ℕ) (u : ℤ)
    (ht : (n₁ : ℤ) - n₂ = (s : ℤ) * t)
    (hu : ((V * n₁ : ℕ) : ℤ) ∣ ((Δ * U * n₂ : ℕ) : ℤ) * u - 1) :
    ((Δ * U * s : ℕ) : ℤ) ∣ sharedCRTReciprocalRoot a t Δ U s n₁ u * (n₁ : ℤ) - a := by
  rw [sharedCRTReciprocalRoot_mul_left a t Δ U V s n₁ n₂ u ht hu]
  refine ⟨a * t * u, ?_⟩
  dsimp only [sharedCRTNumerator]
  ring

theorem sharedCRTReciprocalRoot_right_class (a t : ℤ) (Δ U V s n₁ n₂ : ℕ) (u : ℤ)
    (hn₁ : 0 < n₁) (ht : (n₁ : ℤ) - n₂ = (s : ℤ) * t)
    (hu : ((V * n₁ : ℕ) : ℤ) ∣ ((Δ * U * n₂ : ℕ) : ℤ) * u - 1) :
    ((V * s : ℕ) : ℤ) ∣ sharedCRTReciprocalRoot a t Δ U s n₁ u * (n₂ : ℤ) - a := by
  obtain ⟨k, hk⟩ := hu
  have hnum := sharedCRTReciprocalRoot_mul_left a t Δ U V s n₁ n₂ u ht ⟨k, hk⟩
  have hnz : (n₁ : ℤ) ≠ 0 := by exact_mod_cast hn₁.ne'
  refine ⟨a * t * k, ?_⟩
  apply mul_right_cancel₀ hnz
  calc
    _ = (sharedCRTReciprocalRoot a t Δ U s n₁ u * (n₁ : ℤ)) * n₂ - a * n₁ := by ring
    _ = sharedCRTNumerator a t Δ U s u * n₂ - a * n₁ := by rw [hnum]
    _ = a * t * (s : ℤ) * (((Δ * U * n₂ : ℕ) : ℤ) * u - 1) := by
      dsimp only [sharedCRTNumerator]
      push_cast
      linear_combination -a * ht
    _ = _ := by rw [hk]; push_cast; ring

theorem sharedCRTReciprocalRoot_real_phase (a t : ℤ) (Δ U V s n₁ n₂ : ℕ) (u : ℤ)
    (hΔ : 0 < Δ) (hU : 0 < U) (hV : 0 < V) (hs : 0 < s) (hn₁ : 0 < n₁)
    (ht : (n₁ : ℤ) - n₂ = (s : ℤ) * t)
    (hu : ((V * n₁ : ℕ) : ℤ) ∣ ((Δ * U * n₂ : ℕ) : ℤ) * u - 1) :
    (sharedCRTReciprocalRoot a t Δ U s n₁ u : ℝ) / ((Δ * U * V * s : ℕ) : ℝ) =
      (a : ℝ) / ((Δ * U * V * s * n₁ : ℕ) : ℝ) +
        ((a * t * u : ℤ) : ℝ) / ((V * n₁ : ℕ) : ℝ) := by
  have hnum : (sharedCRTReciprocalRoot a t Δ U s n₁ u : ℝ) * (n₁ : ℝ) =
      (sharedCRTNumerator a t Δ U s u : ℝ) := by
    exact_mod_cast sharedCRTReciprocalRoot_mul_left a t Δ U V s n₁ n₂ u ht hu
  have hnz : (n₁ : ℝ) ≠ 0 := by positivity
  have hΔz : (Δ : ℝ) ≠ 0 := by positivity
  have hUz : (U : ℝ) ≠ 0 := by positivity
  have hVz : (V : ℝ) ≠ 0 := by positivity
  have hsz : (s : ℝ) ≠ 0 := by positivity
  dsimp only [sharedCRTNumerator] at hnum
  push_cast at hnum ⊢
  field_simp [hnz, hΔz, hUz, hVz, hsz]
  linear_combination hnum

end

end Erdos287.PairPrimeMoment
