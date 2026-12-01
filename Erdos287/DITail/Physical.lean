import Erdos287.DITail.Coefficients

namespace Erdos287.DITail

noncomputable section
open Finset
open scoped SchwartzMap FourierTransform

/-- Frequency slack used in the numerical DI truncation. -/
def omega : ℝ := 1 / (10 : ℝ) ^ 18

def height (X V C D : ℝ) : ℝ := 10 * X ^ omega * max 1 (V * C / D)

theorem omega_pos : 0 < omega := by unfold omega; positivity

theorem omega_le_one : omega ≤ 1 := by norm_num [omega]

theorem height_ge_two {X V C D : ℝ} (hX : 1 ≤ X) : 2 ≤ height X V C D := by
  have hpow : 1 ≤ X ^ omega := Real.one_le_rpow hX omega_pos.le
  have hmax : (1 : ℝ) ≤ max 1 (V * C / D) := le_max_left _ _
  unfold height
  nlinarith [mul_le_mul hpow hmax (by norm_num : (0 : ℝ) ≤ 1) (by linarith)]

theorem modulus_div_le_height {X V C D : ℝ} (hX : 1 ≤ X) (hD : 0 < D)
    (v c : ℕ+) (hv : ((v : ℕ) : ℝ) ≤ 2 * V) (hc : ((c : ℕ) : ℝ) ≤ 5 * C) :
    (DIPoisson.cellModulus v c : ℝ) / D ≤ height X V C D * X ^ (-omega) := by
  have hv0 : 0 < V := by
    have hh : (0 : ℝ) < (v : ℕ) := by exact_mod_cast v.pos
    linarith
  have hc0 : 0 < C := by
    have hh : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
    linarith
  have hq : (DIPoisson.cellModulus v c : ℝ) ≤ 10 * (V * C) := by
    simp only [DIPoisson.cellModulus, PNat.mul_coe, Nat.cast_mul]
    nlinarith [mul_le_mul hv hc (by positivity : (0 : ℝ) ≤ (c : ℕ)) (by positivity : 0 ≤ 2 * V)]
  have hX0 : 0 < X := by linarith
  have hcancel : X ^ omega * X ^ (-omega) = 1 := by rw [← Real.rpow_add hX0]; simp
  calc
    _ ≤ 10 * (V * C / D) := by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hq hD.le
    _ ≤ 10 * max 1 (V * C / D) := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    _ = _ := by unfold height; linear_combination -(10 * max 1 (V * C / D)) * hcancel

/-- The product `D H₀` uses only two powers of the ambient length. -/
theorem length_mul_height_le {X V C D : ℝ} (hX : 1 ≤ X) (hD : 0 < D)
    (hDX : D ≤ X) (_hV0 : 0 ≤ V) (hVX : V ≤ X) (hC0 : 0 ≤ C) (hCX : C ≤ X) :
    D * height X V C D ≤ 10 * X ^ omega * X ^ 2 := by
  have hXX : X ≤ X ^ 2 := by nlinarith
  have hVC : V * C ≤ X ^ 2 := by nlinarith [mul_le_mul hVX hCX hC0 (by linarith : 0 ≤ X)]
  have he : D * max 1 (V * C / D) = max D (V * C) := by
    rw [mul_max_of_nonneg _ _ hD.le, mul_one, mul_div_cancel₀ _ hD.ne']
  have hmax : max D (V * C) ≤ X ^ 2 := max_le (hDX.trans hXX) hVC
  calc
    _ = (10 * X ^ omega) * (D * max 1 (V * C / D)) := by unfold height; ring
    _ = (10 * X ^ omega) * max D (V * C) := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- The concrete Fourier tail has the advertised numerical constant and ambient power. -/
theorem physical_tail_bound (r : ℕ) (hr : 2 ≤ r) {X D C U V W : ℝ}
    (hX : 1 ≤ X) (hD : 1 ≤ D) (hDX : D ≤ X)
    (hC : 1 ≤ C) (hCX : C ≤ X) (_hU : 1 ≤ U) (hUX : U ≤ X)
    (hV : 1 ≤ V) (hVX : V ≤ X) (_hW : 1 ≤ W) (hWX : W ≤ X)
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs F Cs B - ∑ h ∈ DIPoisson.finiteFrequencies ⌊height X V C D⌋₊,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      100000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (6 - omega * r) *
        Real.sqrt (coefficientMass Us Vs F B) := by
  have hX0 : 0 < X := by linarith
  have hD0 : 0 < D := by linarith
  have hlen := length_mul_height_le hX hD0 hDX (by linarith) hVX (by linarith) hCX
  have hcard : (Cs.card : ℝ) ≤ 5 * X :=
    (DIZeroFrequency.card_pnat_le Cs (by linarith : 0 ≤ 5 * C) hCs).trans (by linarith)
  have hL1 := coefficientL1_le Us Vs F B hX
    (fun u hu ↦ (hUs u hu).trans (by linarith))
    (fun v hv ↦ (hVs v hv).trans (by linarith)) (hF.trans (by linarith))
  have hraw := block_tail_bound r r (Nat.le_succ _) hr hD0 (height_ge_two hX)
    (Real.rpow_nonneg hX0.le _) C Us Vs F Cs B
    (fun v hv c hc ↦ modulus_div_le_height hX hD0 v c (hVs v hv) (hCs c hc))
  have hcoef0 : 0 ≤ coefficientL1 Us Vs F B :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
  have hheight : 0 ≤ height X V C D := (by linarith [height_ge_two (V := V) (C := C) (D := D) hX])
  have hpow : (X ^ (-omega)) ^ r * X ^ omega * X ^ (5 : ℕ) =
      X ^ (5 + omega - omega * r) := by
    rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_natCast X 5,
      ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-omega)) ^ r) *
        (D * height X V C D) * (Cs.card : ℝ) * coefficientL1 Us Vs F B := by
      convert hraw using 1
      rw [cellL1_eq]
      ring
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-omega)) ^ r) *
        (10 * X ^ omega * X ^ 2) * (5 * X) *
          (3 * X ^ 2 * Real.sqrt (coefficientMass Us Vs F B)) := by
      gcongr
    _ = 3000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (5 + omega - omega * r) *
        Real.sqrt (coefficientMass Us Vs F B) := by
      rw [← hpow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 16 * (r + 1 : ℝ)) r] :
        (3000 : ℝ) * (16 * (r + 1 : ℝ)) ^ r ≤ 100000 * (16 * (r + 1 : ℝ)) ^ r)
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith [omega_le_one]))
        (by positivity) (by positivity)

end

end Erdos287.DITail
