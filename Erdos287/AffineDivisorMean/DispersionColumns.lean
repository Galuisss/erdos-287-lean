import Erdos287.AffineDivisorMean.ResidueCoordinates

/-! The literal B5 factors in residue coordinates: n, (u*n-a)/s, and A_j*u*n+B_j. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

noncomputable def dispersionProgression (N Y u s : ℕ) (a : ℤ) : Finset ℕ :=
  (Finset.Ioc N (N + Y)).filter (fun n : ℕ => ((u * n : ℕ) : ZMod s) = (a : ZMod s))

def dispersionFactorSet {ι : Type*} (J : Finset ι) : Finset (Fin 2 ⊕ ι) := Finset.univ.disjSum J

@[simp] theorem dispersionFactorSet_card {ι : Type*} (J : Finset ι) :
    (dispersionFactorSet J).card = 2 + J.card := by simp [dispersionFactorSet]

def columnSlope {ι : Type*} (A : ι → ℕ) (u s : ℕ) : Fin 2 ⊕ ι → ℕ :=
  Sum.elim (fun i => if i = 0 then s else u) (fun j => A j * u * s)

noncomputable def columnIntercept {ι : Type*} (A : ι → ℕ) (B : ι → ℤ)
    (u s : ℕ) (a : ℤ) : Fin 2 ⊕ ι → ℤ :=
  Sum.elim (fun i => if i = 0 then (residueCoordinate u s a : ℤ)
    else ((u : ℤ) * residueCoordinate u s a - a) / s)
    (fun j => (A j : ℤ) * u * residueCoordinate u s a + B j)

noncomputable def dispersionColumn {ι : Type*} (A : ι → ℕ) (B : ι → ℤ)
    (N Y u s : ℕ) (a : ℤ) : AffineColumn (Fin 2 ⊕ ι) where
  lower := 0
  length := (N + Y) / s
  support := (dispersionProgression N Y u s a).image (fun n => n / s)
  slope := columnSlope A u s
  intercept := columnIntercept A B u s a

def dispersionValue {ι : Type*} (A : ι → ℕ) (B : ι → ℤ)
    (u s : ℕ) (a : ℤ) (n : ℕ) : Fin 2 ⊕ ι → ℤ :=
  Sum.elim (fun i => if i = 0 then (n : ℤ) else ((u : ℤ) * n - a) / s)
    (fun j => (A j : ℤ) * u * n + B j)

noncomputable def dispersionColumnWeight {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (u s : ℕ) (a : ℤ) (n : ℕ) : ℝ :=
  ∏ j ∈ dispersionFactorSet J, ((dispersionValue A B u s a n j).toNat.divisors.card : ℝ)

theorem dispersionProgression_mod (N Y u s : ℕ) [NeZero s] (a : ℤ) (hu : u.Coprime s)
    {n : ℕ} (hn : n ∈ dispersionProgression N Y u s a) : n % s = residueCoordinate u s a :=
  residue_of_product_congruence u s n a hu (Finset.mem_filter.mp hn).2

theorem dispersionProgression_quotient_inj (N Y u s : ℕ) [NeZero s] (a : ℤ) (hu : u.Coprime s) :
    Set.InjOn (fun n => n / s) (dispersionProgression N Y u s a) := by
  intro n hn m hm hh
  have hn' := residue_reconstruction s _ n (dispersionProgression_mod N Y u s a hu hn)
  have hm' := residue_reconstruction s _ m (dispersionProgression_mod N Y u s a hu hm)
  dsimp only at hh
  rw [hh] at hn'
  exact hn'.symm.trans hm'

theorem dispersionColumn_value {ι : Type*} (A : ι → ℕ) (B : ι → ℤ)
    (N Y u s n : ℕ) [NeZero s] (a : ℤ) (hu : u.Coprime s)
    (hn : n ∈ dispersionProgression N Y u s a) (j : Fin 2 ⊕ ι) :
    (((dispersionColumn A B N Y u s a).slope j : ℤ) * (n / s : ℕ) +
      (dispersionColumn A B N Y u s a).intercept j) = dispersionValue A B u s a n j := by
  have hρ := dispersionProgression_mod N Y u s a hu hn
  have hn' := residue_reconstruction s _ n hρ
  have hnInt : (n : ℤ) = residueCoordinate u s a + (s : ℤ) * (n / s : ℕ) := by exact_mod_cast hn'.symm
  cases j with
  | inl i =>
    fin_cases i
    · change (s : ℤ) * (n / s : ℕ) + residueCoordinate u s a = n
      omega
    · change (u : ℤ) * (n / s : ℕ) + ((u : ℤ) * residueCoordinate u s a - a) / s = ((u : ℤ) * n - a) / s
      exact (quotient_affine_identity u s _ n a (NeZero.pos s) hρ (residueCoordinate_compatible u s a hu)).symm
  | inr j =>
    simp only [dispersionColumn, columnSlope, columnIntercept, dispersionValue, Sum.elim_inr]
    simp only [Nat.cast_mul]
    rw [hnInt]
    ring

theorem dispersionColumn_weight_at_quotient {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (N Y u s n : ℕ) [NeZero s] (a : ℤ) (hu : u.Coprime s)
    (hn : n ∈ dispersionProgression N Y u s a) :
    (dispersionColumn A B N Y u s a).weight (dispersionFactorSet J) (n / s) =
      dispersionColumnWeight J A B u s a n := by
  unfold AffineColumn.weight dispersionColumnWeight
  apply Finset.prod_congr rfl
  intro j _hj
  rw [affineNat, dispersionColumn_value A B N Y u s n a hu hn j]

theorem dispersionColumn_interval {ι : Type*} (A : ι → ℕ) (B : ι → ℤ)
    (N Y u s : ℕ) (a : ℤ) (hs : 0 < s) (hNs : s ≤ N + 1) :
    (dispersionColumn A B N Y u s a).support ⊆ Finset.Ioc 0 ((N + Y) / s) := by
  intro t ht
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
  have hn' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
  exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (by omega) hs, Nat.div_le_div_right hn'.2⟩

theorem dispersionColumn_slope {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (N Y u s D : ℕ) (a : ℤ) (hu : 0 < u) (hs : 0 < s) (hD : 1 ≤ D)
    (hA : ∀ j ∈ J, 0 < A j ∧ A j ≤ D) :
    ∀ j ∈ dispersionFactorSet J, 0 < (dispersionColumn A B N Y u s a).slope j ∧
      ∃ c : ℕ, 0 < c ∧ c ≤ D ∧ (dispersionColumn A B N Y u s a).slope j ∣ c * u * s := by
  intro j hj
  cases j with
  | inl i =>
    fin_cases i
    · change 0 < s ∧ ∃ c : ℕ, 0 < c ∧ c ≤ D ∧ s ∣ c * u * s
      exact ⟨hs, 1, by norm_num, hD, by simp⟩
    · change 0 < u ∧ ∃ c : ℕ, 0 < c ∧ c ≤ D ∧ u ∣ c * u * s
      exact ⟨hu, 1, by norm_num, hD, by simp⟩
  | inr j =>
    have hj' : j ∈ J := Finset.inr_mem_disjSum.mp hj
    simp only [dispersionColumn, columnSlope, Sum.elim_inr]
    exact ⟨Nat.mul_pos (Nat.mul_pos (hA j hj').1 hu) hs, A j, (hA j hj').1, (hA j hj').2, dvd_rfl⟩

end Erdos287.AffineDivisorMean
