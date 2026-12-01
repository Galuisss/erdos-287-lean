import Erdos287.RootDistributionReduction.DivisorProgressions
import Erdos287.AffineDivisorMean.DispersionColumns

namespace Erdos287.PairPrimeMoment

noncomputable section

abbrev HBSelection := (ds : List ℕ) → Finset (Fin ds.length)

def factorLeft (ds : List ℕ) (t : Finset (Fin ds.length)) : ℕ := ∏ i ∈ t, ds[i.val]

def factorRight (ds : List ℕ) (t : Finset (Fin ds.length)) : ℕ := ∏ i ∈ tᶜ, ds[i.val]

theorem factorLeft_mul_factorRight (ds : List ℕ) (t : Finset (Fin ds.length)) :
    factorLeft ds t * factorRight ds t = ds.prod := by
  rw [factorLeft, factorRight, Finset.prod_mul_prod_compl, Fin.prod_univ_getElem]

def hbFactorLabels (s : Finset ℕ) (b j : ℕ) : Finset (Σ _ : ℕ, List ℕ) :=
  (dyadicSlice s b).sigma (fun m ↦ HeathBrown.factorizations (2 * j) m)

def hbFactorPair (selection : HBSelection) (z : Σ _ : ℕ, List ℕ) : ℕ × ℕ :=
  (factorLeft z.2 (selection z.2), factorRight z.2 (selection z.2))

def hbGroupedCoefficient (s : Finset ℕ) (b j : ℕ) (selection : HBSelection) (u v : ℕ) : ℂ :=
  ∑ z ∈ (hbFactorLabels s b j).filter (fun z ↦ hbFactorPair selection z = (u, v)),
    ((List.zipWith (fun f d ↦ f d) (HeathBrown.factors (dyadicHBCutoff b) j) z.2).prod : ℝ)

theorem hbFactorPair_product (s : Finset ℕ) (b j : ℕ) (selection : HBSelection)
    {z : Σ _ : ℕ, List ℕ} (hz : z ∈ hbFactorLabels s b j) :
    (hbFactorPair selection z).1 * (hbFactorPair selection z).2 = z.1 := by
  rw [hbFactorPair, factorLeft_mul_factorRight]
  exact HeathBrown.factorizations_prod (Finset.mem_sigma.mp hz).2

theorem hbFactorPair_box (s : Finset ℕ) (b j : ℕ) (selection : HBSelection)
    {z : Σ _ : ℕ, List ℕ} (hz : z ∈ hbFactorLabels s b j) :
    hbFactorPair selection z ∈ Finset.Icc 1 (s.sup id) ×ˢ Finset.Icc 1 (s.sup id) := by
  have hds := (Finset.mem_sigma.mp hz).2
  have hm0 : 0 < z.1 := by
    rw [← HeathBrown.factorizations_prod hds]
    exact List.prod_pos (HeathBrown.factorizations_pos hds)
  have hmB : z.1 ≤ s.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).1).1
  have hp := hbFactorPair_product s b j selection hz
  have hleft : (hbFactorPair selection z).1 ∣ z.1 := hp ▸ dvd_mul_right _ _
  have hright : (hbFactorPair selection z).2 ∣ z.1 := hp ▸ dvd_mul_left _ _
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hleft hm0,
    (Nat.le_of_dvd hm0 hleft).trans hmB⟩, Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hright hm0,
    (Nat.le_of_dvd hm0 hright).trans hmB⟩⟩

/-- Grouping any selected HB factors gives a literal finite bilinear sum.
The grouping coefficient contains every original ordered factor tuple. -/
theorem dyadicFactorBlock_eq_bilinear (s : Finset ℕ) (w : ℕ → ℂ) (b j : ℕ) (selection : HBSelection) :
    dyadicFactorBlock s w b j =
      ∑ u ∈ Finset.Icc 1 (s.sup id), ∑ v ∈ Finset.Icc 1 (s.sup id),
        hbGroupedCoefficient s b j selection u v * w (u * v) := by
  classical
  have hmap : ∀ z ∈ hbFactorLabels s b j,
      hbFactorPair selection z ∈ Finset.Icc 1 (s.sup id) ×ˢ Finset.Icc 1 (s.sup id) :=
    fun z hz ↦ hbFactorPair_box s b j selection hz
  have he : (∑ z ∈ hbFactorLabels s b j,
      ((List.zipWith (fun f d ↦ f d) (HeathBrown.factors (dyadicHBCutoff b) j) z.2).prod : ℝ) * w z.1) =
      dyadicFactorBlock s w b j := by
    simp only [hbFactorLabels, Finset.sum_sigma, dyadicFactorBlock]
  rw [← he]
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [hbGroupedCoefficient, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  have hpair := (Finset.mem_filter.mp hz).2
  have hprod := hbFactorPair_product s b j selection (Finset.mem_filter.mp hz).1
  rw [hpair] at hprod
  simp only [Prod.fst, Prod.snd] at hprod
  rw [hprod]

theorem dyadicFactorBlock_eq_congruence_bilinear (s : Finset ℕ) (b j : ℕ) (selection : HBSelection)
    (q a : ℕ) :
    dyadicFactorBlock s (fun m ↦ if m ≡ a [MOD q] then 1 else 0) b j =
      ∑ u ∈ Finset.Icc 1 (s.sup id), ∑ v ∈ Finset.Icc 1 (s.sup id),
        if u * v ≡ a [MOD q] then hbGroupedCoefficient s b j selection u v else 0 := by
  classical
  rw [dyadicFactorBlock_eq_bilinear s _ b j selection]
  simp only [mul_ite, mul_one, mul_zero]

/-- Squaring a fixed bilinear row retains both product congruences, exactly as
in `TypeIIDeletions.Region.progression`. -/
theorem bilinear_row_square (N Y u q a : ℕ) (c : ℕ → ℂ) :
    (∑ v ∈ Finset.Ioc N (N + Y), if u * v ≡ a [MOD q] then c v else 0) *
        star (∑ v ∈ Finset.Ioc N (N + Y), if u * v ≡ a [MOD q] then c v else 0) =
      ∑ v₁ ∈ AffineDivisorMean.dispersionProgression N Y u q (a : ℤ),
        ∑ v₂ ∈ AffineDivisorMean.dispersionProgression N Y u q (a : ℤ), c v₁ * star (c v₂) := by
  classical
  have heq : (∑ v ∈ Finset.Ioc N (N + Y), if u * v ≡ a [MOD q] then c v else 0) =
      ∑ v ∈ AffineDivisorMean.dispersionProgression N Y u q (a : ℤ), c v := by
    unfold AffineDivisorMean.dispersionProgression
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff]
  rw [heq, star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mul_sum]

end

end Erdos287.PairPrimeMoment
