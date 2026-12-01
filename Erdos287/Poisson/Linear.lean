module

public import Erdos287.Poisson.Labels

/-! Root labels under an invertible linear change of the integer variable. -/

@[expose] public section

noncomputable section

open scoped SchwartzMap FourierTransform

namespace Erdos287.Poisson

/-- Pull a finite root-label set back along multiplication by a unit. -/
def pullbackLabels {q : ℕ} (u : (ZMod q)ˣ) (R : Finset (ZMod q)) : Finset (ZMod q) :=
  R.map u⁻¹.mulLeft.toEmbedding

@[simp] theorem mem_pullbackLabels {q : ℕ} (u : (ZMod q)ˣ)
    (R : Finset (ZMod q)) (b : ZMod q) :
    b ∈ pullbackLabels u R ↔ (u : ZMod q) * b ∈ R := by
  simp [pullbackLabels, Finset.mem_map_equiv, Units.mulLeft_apply]

@[simp] theorem card_pullbackLabels {q : ℕ} (u : (ZMod q)ˣ) (R : Finset (ZMod q)) :
    (pullbackLabels u R).card = R.card := by simp [pullbackLabels]

/-- The full root-label Fourier factor after the linear change. -/
theorem labelPhase_pullback {q : ℕ} (u : (ZMod q)ˣ)
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) (h : ℤ) :
    labelPhase q (pullbackLabels u R) (fun b ↦ w ((u : ZMod q) * b)) h =
      ∑ a ∈ R, w a *
        fourier h (((((↑u⁻¹ : ZMod q) * a).val : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle) := by
  simp [labelPhase, pullbackLabels, Finset.sum_map, Units.mulLeft_apply]

/-- Actual weighted root count under multiplication of the integer variable by a unit. -/
theorem linear_labelCount (f : 𝓢(ℝ, ℂ)) {q : ℕ}
    (u : (ZMod q)ˣ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    (∑' m : ℤ, if (u : ZMod q) * (m : ZMod q) ∈ R then
      w ((u : ZMod q) * (m : ZMod q)) * f m else 0) =
      labelCount f q (pullbackLabels u R) (fun b ↦ w ((u : ZMod q) * b)) := by
  classical
  simp only [labelCount, mem_pullbackLabels]

/-- Absolute convergence of the actual root-class count after the linear change. -/
theorem summable_norm_linear_labelCount (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (u : (ZMod q)ˣ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    Summable (fun m : ℤ ↦ ‖if (u : ZMod q) * (m : ZMod q) ∈ R then
      w ((u : ZMod q) * (m : ZMod q)) * f m else 0‖) := by
  simpa only [mem_pullbackLabels] using
    summable_norm_labelCount f hq (pullbackLabels u R) (fun b ↦ w ((u : ZMod q) * b))

/-- Poisson expansion with the inverse-unit transformed root labels displayed. -/
theorem linear_labelCount_poisson (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (u : (ZMod q)ˣ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    (∑' m : ℤ, if (u : ZMod q) * (m : ZMod q) ∈ R then
      w ((u : ZMod q) * (m : ZMod q)) * f m else 0) =
      (q : ℝ)⁻¹ • ∑' h : ℤ, (𝓕 f) ((h : ℝ) / (q : ℝ)) *
        ∑ a ∈ R, w a *
          fourier h (((((↑u⁻¹ : ZMod q) * a).val : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle) := by
  rw [linear_labelCount, labelCount_poisson f hq]
  simp_rw [labelPhase_pullback]

/-- The linear change preserves the weighted zero-frequency density. -/
theorem linear_labelCount_sub_main (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (u : (ZMod q)ˣ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    (∑' m : ℤ, if (u : ZMod q) * (m : ZMod q) ∈ R then
      w ((u : ZMod q) * (m : ZMod q)) * f m else 0) -
        (q : ℝ)⁻¹ • ((∫ x : ℝ, f x) * ∑ a ∈ R, w a) =
      (q : ℝ)⁻¹ • ∑' h : ℤ,
        labelRemainder f q (pullbackLabels u R) (fun b ↦ w ((u : ZMod q) * b)) h := by
  rw [linear_labelCount]
  convert labelCount_sub_main f hq (pullbackLabels u R)
    (fun b ↦ w ((u : ZMod q) * b)) using 1
  simp [pullbackLabels, Finset.sum_map, Units.mulLeft_apply]

end Erdos287.Poisson
