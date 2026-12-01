import Erdos287.RootDistributionReduction.FiniteConvolution
import Erdos287.RootDistributionReduction.RootTests
import Erdos287.HeathBrown
import Erdos287.FactorableUpper.DyadicCover

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients HeathBrown

def affineFiberWeight {k : ℕ} (A : IntegerTemplate k) (i : Fin k) (L R : ℕ) (w : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ r ∈ Finset.Ioc L R, if A.primeForm i r = m then w r else 0

theorem affineFiber_sum {k : ℕ} (A : IntegerTemplate k) (i : Fin k) (L R : ℕ) (w g : ℕ → ℂ) :
    (∑ m ∈ Finset.Ioc (A.primeForm i L) (A.primeForm i R), g m * affineFiberWeight A i L R w m) =
      ∑ r ∈ Finset.Ioc L R, g (A.primeForm i r) * w r := by
  classical
  unfold affineFiberWeight
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  have hmem : A.primeForm i r ∈ Finset.Ioc (A.primeForm i L) (A.primeForm i R) := by
    have ha := A.primeSlopes_pos i
    obtain ⟨hL, hR⟩ := Finset.mem_Ioc.mp hr
    apply Finset.mem_Ioc.mpr
    change A.primeSlopes i * L + 1 < A.primeSlopes i * r + 1 ∧
      A.primeSlopes i * r + 1 ≤ A.primeSlopes i * R + 1
    constructor <;> nlinarith
  rw [Finset.sum_eq_single (A.primeForm i r)]
  · exact ite_eq_left rfl
  · intro m hm hne
    exact ite_eq_right hne.symm
  · exact fun hnot ↦ (hnot hmem).elim

theorem affine_normalizedMangoldt_sum {k : ℕ} (A : IntegerTemplate k) (i : Fin k) (L R : ℕ) (w : ℕ → ℝ) :
    ((∑ r ∈ Finset.Ioc L R, w r * normalizedMangoldt (A.primeForm i r) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ioc (A.primeForm i L) (A.primeForm i R),
        (ArithmeticFunction.vonMangoldt m : ℂ) * affineFiberWeight A i L R (fun r ↦ (w r : ℂ)) m / (Real.log m : ℂ) := by
  have he := affineFiber_sum A i L R (fun r ↦ (w r : ℂ))
    (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ))
  calc
    _ = ∑ r ∈ Finset.Ioc L R, ((ArithmeticFunction.vonMangoldt (A.primeForm i r) : ℂ) /
        (Real.log (A.primeForm i r) : ℂ)) * (w r : ℂ) := by
      rw [complex_finset_sum]
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Complex.ofReal_mul, normalizedMangoldt, Complex.ofReal_div]
      ring
    _ = ∑ m ∈ Finset.Ioc (A.primeForm i L) (A.primeForm i R),
        ((ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) * affineFiberWeight A i L R (fun r ↦ (w r : ℂ)) m := he.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      ring

def dyadicSlices (s : Finset ℕ) : Finset ℕ := s.image FactorableUpper.dyadicIndex

def dyadicSlice (s : Finset ℕ) (b : ℕ) : Finset ℕ := s.filter (fun m ↦ FactorableUpper.dyadicIndex m = b)

def dyadicHBCutoff (b : ℕ) : ℕ := ⌈(FactorableUpper.dyadicUpper b : ℝ) ^ (1 / 4 : ℝ)⌉₊

def dyadicFactorBlock (s : Finset ℕ) (w : ℕ → ℂ) (b j : ℕ) : ℂ :=
  ∑ m ∈ dyadicSlice s b, ∑ ds ∈ HeathBrown.factorizations (2 * j) m,
    ((List.zipWith (fun f d ↦ f d) (HeathBrown.factors (dyadicHBCutoff b) j) ds).prod : ℝ) * w m

theorem weightedFactorSum_dyadic (s : Finset ℕ) (w : ℕ → ℂ) (b j : ℕ) :
    HeathBrown.weightedFactorSum (dyadicHBCutoff b) j (dyadicSlice s b) w = dyadicFactorBlock s w b j := by
  unfold HeathBrown.weightedFactorSum HeathBrown.factorSum dyadicFactorBlock
  push_cast
  simp only [Finset.sum_mul]

theorem mangoldt_dyadic_block_identity (s : Finset ℕ) (w : ℕ → ℂ) (b : ℕ) :
    (∑ m ∈ dyadicSlice s b, (ArithmeticFunction.vonMangoldt m : ℂ) * w m) =
      4 * dyadicFactorBlock s w b 1 - 6 * dyadicFactorBlock s w b 2 +
        4 * dyadicFactorBlock s w b 3 - dyadicFactorBlock s w b 4 := by
  have hbound : ∀ m ∈ dyadicSlice s b, m ≤ dyadicHBCutoff b ^ 4 := by
    intro m hm
    have hindex := (Finset.mem_filter.mp hm).2
    have hlt := FactorableUpper.lt_dyadicUpper m
    rw [hindex] at hlt
    exact HeathBrown.ceil_cutoff_covers (by positivity : (0 : ℝ) ≤ FactorableUpper.dyadicUpper b)
      (by exact_mod_cast hlt.le)
  have he := HeathBrown.weighted_identity (dyadicHBCutoff b) (dyadicSlice s b) w hbound
  simp only [weightedFactorSum_dyadic] at he
  exact he

theorem mangoldt_dyadic_identity (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ m ∈ s, (ArithmeticFunction.vonMangoldt m : ℂ) * w m) =
      ∑ b ∈ dyadicSlices s, (4 * dyadicFactorBlock s w b 1 - 6 * dyadicFactorBlock s w b 2 +
        4 * dyadicFactorBlock s w b 3 - dyadicFactorBlock s w b 4) := by
  classical
  have hmap : ∀ m ∈ s, FactorableUpper.dyadicIndex m ∈ dyadicSlices s :=
    fun m hm ↦ Finset.mem_image.mpr ⟨m, hm, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro b hb
  exact mangoldt_dyadic_block_identity s w b

theorem dyadicBlock_typeI_or_typeII {s : Finset ℕ} {b j m : ℕ} {ds : List ℕ} {σ : ℝ}
    (hσ : 7 / 24 ≤ σ) (hj : 1 ≤ j) (hm : m ∈ dyadicSlice s b)
    (hds : ds ∈ HeathBrown.factorizations (2 * j) m)
    (hterm : (List.zipWith (fun f d ↦ f d) (HeathBrown.factors (dyadicHBCutoff b) j) ds).prod ≠ 0) :
    (∃ i : Fin ds.length, j ≤ i.val ∧ σ ≤ HeathBrown.factorExponent (FactorableUpper.dyadicUpper b) ds i) ∨
      ∃ t : Finset (Fin ds.length),
        1 - 3 * σ - HeathBrown.dyadicError (FactorableUpper.dyadicUpper b) ≤
          ∑ i ∈ t, HeathBrown.factorExponent (FactorableUpper.dyadicUpper b) ds i ∧
        (∑ i ∈ t, HeathBrown.factorExponent (FactorableUpper.dyadicUpper b) ds i) ≤
          1 / 4 + HeathBrown.dyadicError (FactorableUpper.dyadicUpper b) := by
  have hm0 : 0 < m := by
    rw [← HeathBrown.factorizations_prod hds]
    exact List.prod_pos (HeathBrown.factorizations_pos hds)
  have hb2 : 2 ≤ FactorableUpper.dyadicUpper b := by
    unfold FactorableUpper.dyadicUpper
    rw [pow_succ]
    have hh : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  have hx : (1 : ℝ) < FactorableUpper.dyadicUpper b := by exact_mod_cast (show 1 < FactorableUpper.dyadicUpper b by omega)
  have hindex := (Finset.mem_filter.mp hm).2
  have hlo : 2 ^ b ≤ m := by
    have hh : 2 ^ FactorableUpper.dyadicIndex m ≤ m := Nat.pow_log_le_self 2 hm0.ne'
    rwa [hindex] at hh
  have hnlo : (FactorableUpper.dyadicUpper b : ℝ) / 2 ≤ m := by
    have hh : (2 : ℝ) ^ b ≤ m := by exact_mod_cast hlo
    unfold FactorableUpper.dyadicUpper
    push_cast
    rw [pow_succ]
    nlinarith only [hh]
  have hnhi : (m : ℝ) ≤ FactorableUpper.dyadicUpper b := by
    have hh := FactorableUpper.lt_dyadicUpper m
    rw [hindex] at hh
    exact_mod_cast hh.le
  exact HeathBrown.dyadic_factorization_typeI_or_typeII hx hσ hj hds hterm hnlo hnhi

attribute [local irreducible] sieveDimension M26

def rootClassTestWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q a r : ℕ) : ℝ :=
  if r ≡ a [MOD q] then baseSieveWeight A e N hN r else 0

def rootPrimeTest {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q a m : ℕ) : ℂ :=
  affineFiberWeight A (e (.inl 0)) L R (fun r ↦ (rootClassTestWeight A e N hN q a r : ℂ)) m / (Real.log m : ℂ)

def rootHBBlock {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q a b j : ℕ) : ℂ :=
  dyadicFactorBlock (Finset.Ioc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R))
    (rootPrimeTest A e N hN L R q a) b j

/-- Actual root-class normalized-Mangoldt sums are exact finite two-, four-, six-,
and eight-factor Heath–Brown sums on their binary prime-variable blocks. -/
theorem rootTestMass_mangoldt_HB_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    (rootTestMass A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) q : ℂ) =
      ∑ a ∈ rootClasses A (e (.inl 1)) q,
        ∑ b ∈ dyadicSlices (Finset.Ioc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)),
          (4 * rootHBBlock A e N hN L R q a b 1 - 6 * rootHBBlock A e N hN L R q a b 2 +
            4 * rootHBBlock A e N hN L R q a b 3 - rootHBBlock A e N hN L R q a b 4) := by
  classical
  unfold rootTestMass finiteRootMass
  rw [complex_finset_sum]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _ = ((∑ r ∈ Finset.Ioc L R, rootClassTestWeight A e N hN q a r *
        normalizedMangoldt (A.primeForm (e (.inl 0)) r) : ℝ) : ℂ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      simp only [rootClassTestWeight, ite_mul, zero_mul]
    _ = ∑ m ∈ Finset.Ioc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R),
        (ArithmeticFunction.vonMangoldt m : ℂ) * rootPrimeTest A e N hN L R q a m := by
      rw [affine_normalizedMangoldt_sum]
      apply Finset.sum_congr rfl
      intro m hm
      unfold rootPrimeTest
      ring
    _ = _ := mangoldt_dyadic_identity _ _

end

end Erdos287.PairPrimeMoment
