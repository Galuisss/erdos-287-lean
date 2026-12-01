import Erdos287.DITail.Coefficients
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow.Arithmetic

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset PairPrimeMoment
open scoped SchwartzMap FourierTransform

def completionHeight (ε X V C D : ℝ) : ℝ :=
  10 * X ^ ε * max 1 (V * C / D)

theorem completionHeight_ge_two {ε X V C D : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε) :
    2 ≤ completionHeight ε X V C D := by
  have hp : 1 ≤ X ^ ε := Real.one_le_rpow hX hε
  have hm : (1 : ℝ) ≤ max 1 (V * C / D) := le_max_left _ _
  unfold completionHeight
  nlinarith [mul_le_mul hp hm (by norm_num : (0 : ℝ) ≤ 1) (by linarith)]

theorem modulus_div_le_completionHeight {ε X V C D : ℝ}
    (hX : 1 ≤ X) (hD : 0 < D) (v c : ℕ+)
    (hv : ((v : ℕ) : ℝ) ≤ 2 * V) (hc : ((c : ℕ) : ℝ) ≤ 5 * C) :
    (DIPoisson.cellModulus v c : ℝ) / D ≤
      completionHeight ε X V C D * X ^ (-ε) := by
  have hv0 : 0 < V := by
    have hh : (0 : ℝ) < (v : ℕ) := by exact_mod_cast v.pos
    linarith
  have hc0 : 0 < C := by
    have hh : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
    linarith
  have hq : (DIPoisson.cellModulus v c : ℝ) ≤ 10 * (V * C) := by
    simp only [DIPoisson.cellModulus, PNat.mul_coe, Nat.cast_mul]
    nlinarith [mul_le_mul hv hc (by positivity : (0 : ℝ) ≤ (c : ℕ))
      (by positivity : 0 ≤ 2 * V)]
  have hX0 : 0 < X := by linarith
  have hcancel : X ^ ε * X ^ (-ε) = 1 := by
    rw [← Real.rpow_add hX0]
    simp
  calc
    _ ≤ 10 * (V * C / D) := by
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hq hD.le
    _ ≤ 10 * max 1 (V * C / D) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    _ = _ := by
      unfold completionHeight
      linear_combination -(10 * max 1 (V * C / D)) * hcancel

theorem length_mul_completionHeight_le {ε X V C D : ℝ}
    (hX : 1 ≤ X) (hD : 0 < D) (hDX : D ≤ X)
    (hVX : V ≤ X) (hC : 0 ≤ C) (hCX : C ≤ X) :
    D * completionHeight ε X V C D ≤ 10 * X ^ ε * X ^ 2 := by
  have hXX : X ≤ X ^ 2 := by nlinarith
  have hVC : V * C ≤ X ^ 2 := by
    nlinarith [mul_le_mul hVX hCX hC (by linarith : 0 ≤ X)]
  have he : D * max 1 (V * C / D) = max D (V * C) := by
    rw [mul_max_of_nonneg _ _ hD.le, mul_one, mul_div_cancel₀ _ hD.ne']
  have hmax : max D (V * C) ≤ X ^ 2 := max_le (hDX.trans hXX) hVC
  calc
    _ = (10 * X ^ ε) * (D * max 1 (V * C / D)) := by
      unfold completionHeight
      ring
    _ = (10 * X ^ ε) * max D (V * C) := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- The actual Fourier tail, including the factor-three rounded cutoff window. -/
theorem physical_tail_bound (r : ℕ) (hr : 2 ≤ r) {ε X H D C U V W : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : 1 ≤ X)
    (hD : 1 ≤ D) (hDX : D ≤ X) (hC : 1 ≤ C) (hCX : C ≤ X)
    (hUX : U ≤ X) (hVX : V ≤ X) (hWX : W ≤ X)
    (hHlo : completionHeight ε X V C D ≤ H)
    (hHhi : H ≤ 3 * completionHeight ε X V C D)
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      100000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (6 - ε * r) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hX0 : 0 < X := by linarith
  have hD0 : 0 < D := by linarith
  have hH : 2 ≤ H := (completionHeight_ge_two hX hε).trans hHlo
  have hlen : D * H ≤ 30 * X ^ ε * X ^ 2 := by
    calc
      _ ≤ D * (3 * completionHeight ε X V C D) :=
        mul_le_mul_of_nonneg_left hHhi hD0.le
      _ = 3 * (D * completionHeight ε X V C D) := by ring
      _ ≤ 3 * (10 * X ^ ε * X ^ 2) :=
        mul_le_mul_of_nonneg_left
          (length_mul_completionHeight_le hX hD0 hDX hVX (by linarith) hCX)
          (by norm_num)
      _ = _ := by ring
  have hcard : (Cs.card : ℝ) ≤ 5 * X :=
    (DIZeroFrequency.card_pnat_le Cs (by linarith : 0 ≤ 5 * C) hCs).trans
      (by linarith)
  have hL1 := DITail.coefficientL1_le Us Vs F B hX
    (fun u hu ↦ (hUs u hu).trans (by linarith))
    (fun v hv ↦ (hVs v hv).trans (by linarith)) (hF.trans (by linarith))
  have hcoef0 : 0 ≤ DITail.coefficientL1 Us Vs F B :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
  have hqD (v : ℕ+) (hv : v ∈ Vs) (c : ℕ+) (hc : c ∈ Cs) :
      (DIPoisson.cellModulus v c : ℝ) / D ≤ H * X ^ (-ε) :=
    (modulus_div_le_completionHeight hX hD0 v c (hVs v hv) (hCs c hc)).trans
      (mul_le_mul_of_nonneg_right hHlo (Real.rpow_nonneg hX0.le _))
  have hraw := DITail.block_tail_bound r r (Nat.le_succ _) hr hD0 hH
    (Real.rpow_nonneg hX0.le _) C Us Vs F Cs B hqD
  have hpow : (X ^ (-ε)) ^ r * X ^ ε * X ^ (5 : ℕ) =
      X ^ (5 + ε - ε * r) := by
    rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_natCast X 5,
      ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-ε)) ^ r) *
        (D * H) * (Cs.card : ℝ) * DITail.coefficientL1 Us Vs F B := by
      convert hraw using 1
      rw [DITail.cellL1_eq]
      ring
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-ε)) ^ r) *
        (30 * X ^ ε * X ^ 2) * (5 * X) *
          (3 * X ^ 2 * Real.sqrt (DITail.coefficientMass Us Vs F B)) := by
      gcongr
    _ = 9000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (5 + ε - ε * r) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
      rw [← hpow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul
        (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 16 * (r + 1 : ℝ)) r] :
          (9000 : ℝ) * (16 * (r + 1 : ℝ)) ^ r ≤
            100000 * (16 * (r + 1 : ℝ)) ^ r)
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
        (by positivity) (by positivity)

theorem rounded_physical_tail_bound (r : ℕ) (hr : 2 ≤ r) {ε X D C U V W : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : 1 ≤ X)
    (hD : 1 ≤ D) (hDX : D ≤ X) (hC : 1 ≤ C) (hCX : C ≤ X)
    (hUX : U ≤ X) (hVX : V ≤ X) (hWX : W ≤ X)
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B -
      ∑ h ∈ DIPoisson.finiteFrequencies
        (secondHRoundHeight (completionHeight ε X V C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      100000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (6 - ε * r) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hh := secondHRoundHeight_bounds
    (show 1 ≤ completionHeight ε X V C D by
      linarith [completionHeight_ge_two (V := V) (C := C) (D := D) hX hε])
  simpa only [Nat.floor_natCast] using
    physical_tail_bound r hr hε hε1 hX hD hDX hC hCX hUX hVX hWX
      hh.1 hh.2 Us Vs Cs F hUs hVs hCs hF B

end

end Erdos287.ClassicalDI.CorrectedBound
