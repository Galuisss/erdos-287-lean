import Erdos287.SieveModelIntegral.Reindex

/-! Concrete coordinate permutations for one and two marked prime forms. -/

namespace Erdos287.SieveModelIntegral

noncomputable section

open KernelIntegrals

def oneMarkedEquiv {k : ℕ} (i : Fin k) : (Fin 1 ⊕ Fin (k - 1)) ≃ Fin k := by
  let hdim : 1 + (k - 1) = k := by have hi := i.isLt; omega
  let e := finSumFinEquiv.trans (finCongr hdim)
  exact e.trans (Equiv.swap (e (.inl 0)) i)

@[simp] theorem oneMarkedEquiv_marked {k : ℕ} (i : Fin k) :
    oneMarkedEquiv i (.inl 0) = i := by
  simp [oneMarkedEquiv]

theorem oneMarkedEquiv_retained_ne {k : ℕ} (i : Fin k) (j : Fin (k - 1)) :
    oneMarkedEquiv i (.inr j) ≠ i := by
  rw [← oneMarkedEquiv_marked i]
  intro h
  have hc := (oneMarkedEquiv i).injective h
  cases hc

private theorem two_le_of_ne {k : ℕ} (i j : Fin k) (hij : i ≠ j) : 2 ≤ k := by
  by_contra h
  have hval : i.val = j.val := by have hi := i.isLt; have hj := j.isLt; omega
  exact hij (Fin.ext hval)

def twoMarkedEquiv {k : ℕ} (i j : Fin k) (hij : i ≠ j) : (Fin 2 ⊕ Fin (k - 2)) ≃ Fin k := by
  let hdim : 2 + (k - 2) = k := by have := two_le_of_ne i j hij; omega
  let e₀ := finSumFinEquiv.trans (finCongr hdim)
  let e₁ := e₀.trans (Equiv.swap (e₀ (.inl 0)) i)
  exact e₁.trans (Equiv.swap (e₁ (.inl 1)) j)

@[simp] theorem twoMarkedEquiv_first {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    twoMarkedEquiv i j hij (.inl 0) = i := by
  let hdim : 2 + (k - 2) = k := by have := two_le_of_ne i j hij; omega
  let e₀ := finSumFinEquiv.trans (finCongr hdim)
  let e₁ := e₀.trans (Equiv.swap (e₀ (.inl 0)) i)
  change Equiv.swap (e₁ (.inl 1)) j (e₁ (.inl 0)) = i
  have hfirst : e₁ (.inl 0) = i := by simp [e₁]
  have hne : e₁ (.inl 1) ≠ i := by
    rw [← hfirst]
    intro h
    exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inl.inj (e₁.injective h))
  rw [hfirst]
  exact Equiv.swap_apply_of_ne_of_ne hne.symm hij

@[simp] theorem twoMarkedEquiv_second {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    twoMarkedEquiv i j hij (.inl 1) = j := by
  simp [twoMarkedEquiv]

attribute [local irreducible] sieveDimension

theorem single_marked_model_integral (i : Fin sieveDimension) {N : ℝ} (hN : 1 < N) :
    (Real.log N : ℂ) ^ (sieveDimension - 1) *
      (∫ st, markedPoleModel (oneMarkedEquiv i) N sieveKernelH sieveDelta st) =
      (sieveSmoothJ : ℂ) :=
  markedPoleModel_integral (oneMarkedEquiv i) (by have := sieveDimension_ge_26; omega)
    (by norm_num [sieveDelta]) hN

theorem pair_marked_model_integral (i j : Fin sieveDimension) (hij : i ≠ j)
    {N : ℝ} (hN : 1 < N) :
    (Real.log N : ℂ) ^ (sieveDimension - 2) *
      (∫ st, markedPoleModel (twoMarkedEquiv i j hij) N sieveKernelH sieveDelta st) =
      (sieveSmoothL : ℂ) :=
  markedPoleModel_integral (twoMarkedEquiv i j hij) (by have := sieveDimension_ge_26; omega)
    (by norm_num [sieveDelta]) hN

end

end Erdos287.SieveModelIntegral
