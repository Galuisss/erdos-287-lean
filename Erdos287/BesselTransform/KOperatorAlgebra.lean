import Erdos287.BesselTransform.KTestParts
import Erdos287.BesselTransform.FourierParts

/-! Finite algebra of the logarithmic test operator, without any asymptotic inputs. -/

namespace Erdos287.BesselTransform

noncomputable section

open scoped Topology ContDiff

@[fun_prop] lemma smooth_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv j hf

/-- Exponential modes used only to carry out the finite differential-operator calculation. -/
def kMode (f : ℝ → ℂ) (k j : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (((2 * k : ℕ) : ℂ) * (u : ℂ)) * iteratedDeriv j f u

@[fun_prop] lemma kMode_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) :
    ContDiff ℝ ∞ (kMode f k j) := by
  unfold kMode
  exact (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ ↦ Complex.exp (((2 * k : ℕ) : ℂ) * (u : ℂ)))).mul
    (smooth_iteratedDeriv hf j)

lemma kMode_zero (f : ℝ → ℂ) (j : ℕ) : kMode f 0 j = iteratedDeriv j f := by
  funext u
  simp [kMode]

lemma hasDerivAt_kMode {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) (u : ℝ) :
    HasDerivAt (kMode f k j)
      ((((2 * k : ℕ) : ℂ) * kMode f k j u) + kMode f k (j + 1) u) u := by
  have hF : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f u) u := by
    rw [iteratedDeriv_succ]
    exact ((smooth_iteratedDeriv hf j).differentiable (by simp) u).hasDerivAt
  change HasDerivAt (fun u : ℝ ↦ Complex.exp (((2 * k : ℕ) : ℂ) * (u : ℂ)) * iteratedDeriv j f u) _ u
  convert! (hasDerivAt_exp_linear ((2 * k : ℕ) : ℂ) u).mul hF using 1
  dsimp [kMode]
  ring

lemma hasDerivAt_deriv_kMode {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) (u : ℝ) :
    HasDerivAt (deriv (kMode f k j))
      (4 * (k : ℂ) ^ 2 * kMode f k j u +
        4 * (k : ℂ) * kMode f k (j + 1) u + kMode f k (j + 2) u) u := by
  have hD : deriv (kMode f k j) = fun s ↦ ((2 * k : ℕ) : ℂ) * kMode f k j s + kMode f k (j + 1) s :=
    funext (fun s ↦ (hasDerivAt_kMode hf k j s).deriv)
  rw [hD]
  have hd := ((hasDerivAt_kMode hf k j u).const_mul ((2 * k : ℕ) : ℂ)).add
    (hasDerivAt_kMode hf k (j + 1) u)
  convert! hd using 1
  push_cast
  norm_num only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 by norm_num]
  ring

lemma argument_mul_kMode (f : ℝ → ℂ) (k j : ℕ) (u : ℝ) :
    (Real.exp u : ℂ) ^ 2 * kMode f k j u = kMode f (k + 1) j u := by
  simp only [kMode]
  rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

lemma kTestOperator_mode {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) :
    kTestOperator (kMode f k j) = fun u ↦
      kMode f (k + 1) j u - kMode f k (j + 2) u -
        (4 * (k : ℂ)) * kMode f k (j + 1) u - (4 * (k : ℂ) ^ 2) * kMode f k j u := by
  funext u
  rw [kTestOperator, (hasDerivAt_deriv_kMode hf k j u).deriv, argument_mul_kMode]
  ring

lemma kTestOperator_sub {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    kTestOperator (fun u ↦ f u - g u) = fun u ↦ kTestOperator f u - kTestOperator g u := by
  have hf₁ := (contDiff_infty_iff_deriv.mp hf).2
  have hg₁ := (contDiff_infty_iff_deriv.mp hg).2
  have hD₁ : deriv (fun u ↦ f u - g u) = fun u ↦ deriv f u - deriv g u :=
    funext (fun u ↦ (((hf.differentiable (by simp) u).hasDerivAt).sub
      ((hg.differentiable (by simp) u).hasDerivAt)).deriv)
  funext u
  have hD₂ : deriv (fun u ↦ deriv f u - deriv g u) u = deriv (deriv f) u - deriv (deriv g) u :=
    (((hf₁.differentiable (by simp) u).hasDerivAt).sub
      ((hg₁.differentiable (by simp) u).hasDerivAt)).deriv
  simp only [kTestOperator]
  rw [hD₁, hD₂]
  ring

lemma kTestOperator_const_mul (c : ℂ) (f : ℝ → ℂ) :
    kTestOperator (fun u ↦ c * f u) = fun u ↦ c * kTestOperator f u := by
  funext u
  simp only [kTestOperator, deriv_const_mul_field']
  ring

lemma kTestOperator_zero : kTestOperator (fun _ : ℝ ↦ (0 : ℂ)) = 0 := by
  funext u
  simp [kTestOperator]

/-- Explicit finite expansion of the three adjoint Bessel operators. -/
theorem kTestOperator_cube {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    kTestOperator (kTestOperator (kTestOperator f)) = fun u ↦
      kMode f 3 0 u - 3 * kMode f 2 2 u - 12 * kMode f 2 1 u - 20 * kMode f 2 0 u +
        3 * kMode f 1 4 u + 12 * kMode f 1 3 u + 28 * kMode f 1 2 u +
          32 * kMode f 1 1 u + 16 * kMode f 1 0 u - kMode f 0 6 u := by
  have hf0 : kMode f 0 0 = f := by rw [kMode_zero]; simp
  calc
    _ = kTestOperator (kTestOperator (kTestOperator (kMode f 0 0))) := by rw [hf0]
    _ = _ := by
      simp (disch := fun_prop) only [kTestOperator_mode, kTestOperator_sub, kTestOperator_const_mul,
        kTestOperator_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_mul, Nat.reduceAdd]
      funext u
      ring

end
end Erdos287.BesselTransform
