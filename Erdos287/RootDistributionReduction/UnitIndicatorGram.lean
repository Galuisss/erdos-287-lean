import Erdos287.RootDistributionReduction.PeriodicGram
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.GCDMonoid.Finset

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

local instance indicatorGramLcmNeZero (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] : NeZero (Nat.lcm q₁ q₂) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩

theorem zmod_sum_units_of_support (q : ℕ) [NeZero q] (F : ZMod q → ℂ)
    (hF : ∀ z, ¬IsUnit z → F z = 0) :
    (∑ z : ZMod q, F z) = ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  classical
  have he : (∑ u : (ZMod q)ˣ, F (u : ZMod q)) = ∑ z ∈ univ.filter IsUnit, F z := by
    apply sum_bij (fun (u : (ZMod q)ˣ) _ ↦ (u : ZMod q))
    · intro u hu; exact mem_filter.mpr ⟨mem_univ _, u.isUnit⟩
    · intro u hu v hv huv; exact Units.val_injective huv
    · intro z hz
      obtain ⟨u, hu⟩ := (mem_filter.mp hz).2
      exact ⟨u, mem_univ _, hu⟩
    · intro u hu; rfl
  rw [he]
  symm
  apply sum_subset (filter_subset _ _)
  intro z hz hn
  exact hF z (fun hu ↦ hn (mem_filter.mpr ⟨hz, hu⟩))

def periodicUnitIndicator (q : ℕ) (z : ZMod q) : ℂ := by
  classical
  exact if IsUnit z then 1 else 0

theorem zmod_sum_unitIndicator (q : ℕ) [NeZero q] :
    (∑ z : ZMod q, periodicUnitIndicator q z) = (q.totient : ℂ) := by
  classical
  rw [zmod_sum_units_of_support q _ (fun z hz ↦ by rw [periodicUnitIndicator, ite_eq_right hz])]
  simp only [periodicUnitIndicator, Units.isUnit, ite_true, sum_const, card_univ,
    nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]

theorem isUnit_cast_pair_lcm (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (z : ZMod (Nat.lcm q₁ q₂)) :
    (IsUnit ((ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) z) ∧
      IsUnit ((ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) z)) ↔ IsUnit z := by
  constructor
  · intro h
    have hc (q : ℕ) [NeZero q] (hq : q ∣ Nat.lcm q₁ q₂)
        (hu : IsUnit ((ZMod.castHom hq (ZMod q)) z)) : z.val.Coprime q := by
      apply (ZMod.isUnit_iff_coprime z.val q).mp
      have he := congrArg (ZMod.castHom hq (ZMod q)) (ZMod.natCast_zmod_val z)
      have he' : (z.val : ZMod q) = (ZMod.castHom hq (ZMod q)) z := by
        simpa only [map_natCast] using he
      rw [he']
      exact hu
    have hcop := (hc q₁ (Nat.dvd_lcm_left q₁ q₂) h.1).mul_right
      (hc q₂ (Nat.dvd_lcm_right q₁ q₂) h.2)
    have hL := Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul q₁ q₂) hcop
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime z.val (Nat.lcm q₁ q₂)).mpr hL
  · rintro ⟨u, rfl⟩
    exact ⟨(ZMod.unitsMap (Nat.dvd_lcm_left q₁ q₂) u).isUnit,
      (ZMod.unitsMap (Nat.dvd_lcm_right q₁ q₂) u).isUnit⟩

theorem periodicUnitIndicator_correlation (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] :
    periodicRootCorrelation q₁ q₂ (periodicUnitIndicator q₁) (periodicUnitIndicator q₂) =
      ((Nat.lcm q₁ q₂).totient : ℂ) / (Nat.lcm q₁ q₂ : ℂ) := by
  classical
  have he (z : ZMod (Nat.lcm q₁ q₂)) :
      periodicUnitIndicator q₁ ((ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) z) *
        star (periodicUnitIndicator q₂ ((ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) z)) =
          periodicUnitIndicator (Nat.lcm q₁ q₂) z := by
    have hi := isUnit_cast_pair_lcm q₁ q₂ z
    by_cases hz : IsUnit z
    · have hh := hi.mpr hz
      simp only [periodicUnitIndicator, hz, hh.1, hh.2, ite_true, star_one, mul_one]
    · by_cases h₁ : IsUnit ((ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) z)
      · have h₂ : ¬IsUnit ((ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) z) :=
          fun hh ↦ hz (hi.mp ⟨h₁, hh⟩)
        simp only [periodicUnitIndicator, hz, h₁, h₂, ite_true, ite_false, star_zero, mul_zero]
      · simp only [periodicUnitIndicator, hz, h₁, ite_false, zero_mul]
  simp only [periodicRootCorrelation, he, zmod_sum_unitIndicator]
  ring

/-- The exact totient/lcm matrix of all principal-character correction
terms is positive semidefinite, with arbitrary signed root weights. -/
theorem totient_lcm_gram_nonneg {ι : Type*} [Fintype ι] (I : Finset ι) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (C : ι → ℂ) :
    0 ≤ (∑ i ∈ I, ∑ j ∈ I, C i * star (C j) *
      (((Nat.lcm (q i) (q j)).totient : ℂ) / (Nat.lcm (q i) (q j) : ℂ))).re := by
  classical
  let Q := (univ : Finset ι).lcm q
  letI : NeZero Q := ⟨lcm_ne_zero_iff.mpr (fun i hi ↦ NeZero.ne (q i))⟩
  have h := periodicGram_nonneg I q (fun i z ↦ C i * periodicUnitIndicator (q i) z) Q
    (fun i ↦ dvd_lcm (mem_univ i))
  simpa only [periodicRootCorrelation_scalar, periodicUnitIndicator_correlation] using h

end

end Erdos287.PairPrimeMoment
