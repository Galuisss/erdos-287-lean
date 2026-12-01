import Mathlib.Data.Nat.Squarefree

namespace Erdos287.PairPrimeMoment

def mainPrimitive (q r : ℕ) : ℕ := q / Nat.gcd q r

def crossAuxDivisor (q r a : ℕ) : ℕ := Nat.gcd (mainPrimitive q r) a

def crossAuxPrimitive (q r a : ℕ) : ℕ :=
  mainPrimitive q r / crossAuxDivisor q r a

theorem mainPrimitive_dvd (q r : ℕ) : mainPrimitive q r ∣ q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q r)

theorem crossAuxPrimitive_dvd (q r a : ℕ) : crossAuxPrimitive q r a ∣ q :=
  (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (mainPrimitive q r) a)).trans
    (mainPrimitive_dvd q r)

theorem crossAuxDivisor_dvd_aux (q r a : ℕ) : crossAuxDivisor q r a ∣ a :=
  Nat.gcd_dvd_right _ _

theorem mainPrimitive_eq_crossAux (q r a : ℕ) :
    mainPrimitive q r = crossAuxDivisor q r a * crossAuxPrimitive q r a :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

theorem crossAuxPrimitive_coprime_aux {q r a : ℕ}
    (hq : Squarefree q) (ha : a ≠ 0) : (crossAuxPrimitive q r a).Coprime a :=
  Nat.coprime_div_gcd_of_squarefree (hq.squarefree_of_dvd (mainPrimitive_dvd q r)) ha

theorem crossAuxPrimitive_coprime_main {q r a : ℕ}
    (hq : Squarefree q) (hr : r ≠ 0) : (crossAuxPrimitive q r a).Coprime r :=
  (Nat.coprime_div_gcd_of_squarefree hq hr).of_dvd_left
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

theorem crossAuxPrimitive_coprime {q₁ q₂ a₁ a₂ : ℕ}
    (hq₁ : Squarefree q₁) (hq₂ : q₂ ≠ 0) :
    (crossAuxPrimitive q₁ q₂ a₂).Coprime (crossAuxPrimitive q₂ q₁ a₁) :=
  (crossAuxPrimitive_coprime_main hq₁ hq₂).of_dvd_right
    (crossAuxPrimitive_dvd q₂ q₁ a₁)

theorem crossAuxPrimitive_coprime_fixed {F q₁ q₂ a₁ a₂ : ℕ}
    (hq₁ : Squarefree q₁) (hq₂ : q₂ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hown : q₁.Coprime (F * a₁)) :
    (crossAuxPrimitive q₁ q₂ a₂).Coprime (F * Nat.gcd q₁ q₂ * Nat.lcm a₁ a₂) := by
  have hdiv := crossAuxPrimitive_dvd q₁ q₂ a₂
  have hF := (hown.of_dvd_left hdiv).of_dvd_right (dvd_mul_right F a₁)
  have ha₁ := (hown.of_dvd_left hdiv).of_dvd_right (dvd_mul_left a₁ F)
  have hg := (crossAuxPrimitive_coprime_main (a := a₂) hq₁ hq₂).of_dvd_right
    (Nat.gcd_dvd_right q₁ q₂)
  have ha₂' := crossAuxPrimitive_coprime_aux (r := q₂) hq₁ ha₂
  exact (hF.mul_right hg).mul_right
    ((ha₁.mul_right ha₂').of_dvd_right (Nat.lcm_dvd_mul a₁ a₂))

theorem lcm_aux_mainPrimitive {q₁ q₂ a₁ a₂ : ℕ}
    (hq₁ : Squarefree q₁) (hq₂ : Squarefree q₂)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hown₁ : q₁.Coprime a₁) (hown₂ : q₂.Coprime a₂) :
    Nat.lcm (a₁ * mainPrimitive q₁ q₂) (a₂ * mainPrimitive q₂ q₁) =
      Nat.lcm a₁ a₂ * crossAuxPrimitive q₁ q₂ a₂ * crossAuxPrimitive q₂ q₁ a₁ := by
  let u := crossAuxPrimitive q₁ q₂ a₂
  let v := crossAuxPrimitive q₂ q₁ a₁
  let B := Nat.lcm a₁ a₂
  have hu : u.Coprime a₁ := hown₁.of_dvd_left (crossAuxPrimitive_dvd _ _ _)
  have hv : v.Coprime a₂ := hown₂.of_dvd_left (crossAuxPrimitive_dvd _ _ _)
  have huB : u.Coprime B :=
    (hu.mul_right (crossAuxPrimitive_coprime_aux hq₁ ha₂)).of_dvd_right
      (Nat.lcm_dvd_mul a₁ a₂)
  have hvB : v.Coprime B :=
    ((crossAuxPrimitive_coprime_aux hq₂ ha₁).mul_right hv).of_dvd_right
      (Nat.lcm_dvd_mul a₁ a₂)
  have huv : u.Coprime v := crossAuxPrimitive_coprime hq₁ hq₂.ne_zero
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · rw [mainPrimitive_eq_crossAux q₁ q₂ a₂, ← mul_assoc]
      have hd : a₁ * crossAuxDivisor q₁ q₂ a₂ ∣ B :=
        (hown₁.of_dvd_left (mainPrimitive_dvd q₁ q₂) |>.of_dvd_left
          (Nat.gcd_dvd_left _ _)).symm.mul_dvd_of_dvd_of_dvd
            (Nat.dvd_lcm_left a₁ a₂)
            ((crossAuxDivisor_dvd_aux q₁ q₂ a₂).trans (Nat.dvd_lcm_right a₁ a₂))
      exact (Nat.mul_dvd_mul_right hd u).trans (dvd_mul_right (B * u) v)
    · rw [mainPrimitive_eq_crossAux q₂ q₁ a₁, ← mul_assoc]
      have hd : a₂ * crossAuxDivisor q₂ q₁ a₁ ∣ B :=
        (hown₂.of_dvd_left (mainPrimitive_dvd q₂ q₁) |>.of_dvd_left
          (Nat.gcd_dvd_left _ _)).symm.mul_dvd_of_dvd_of_dvd
            (Nat.dvd_lcm_right a₁ a₂)
            ((crossAuxDivisor_dvd_aux q₂ q₁ a₁).trans (Nat.dvd_lcm_left a₁ a₂))
      exact (Nat.mul_dvd_mul_right hd v).trans (by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using dvd_mul_left (B * v) u)
  · have hB : B ∣ Nat.lcm (a₁ * mainPrimitive q₁ q₂) (a₂ * mainPrimitive q₂ q₁) :=
      Nat.lcm_dvd
        ((dvd_mul_right a₁ _).trans (Nat.dvd_lcm_left _ _))
        ((dvd_mul_right a₂ _).trans (Nat.dvd_lcm_right _ _))
    have hu' : u ∣ Nat.lcm (a₁ * mainPrimitive q₁ q₂) (a₂ * mainPrimitive q₂ q₁) :=
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans
        ((dvd_mul_left (mainPrimitive q₁ q₂) a₁).trans (Nat.dvd_lcm_left _ _))
    have hv' : v ∣ Nat.lcm (a₁ * mainPrimitive q₁ q₂) (a₂ * mainPrimitive q₂ q₁) :=
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans
        ((dvd_mul_left (mainPrimitive q₂ q₁) a₂).trans (Nat.dvd_lcm_right _ _))
    exact (hvB.symm.mul_left huv).mul_dvd_of_dvd_of_dvd
      (huB.symm.mul_dvd_of_dvd_of_dvd hB hu') hv'

theorem canonical_pair_period {F q₁ q₂ a₁ a₂ : ℕ}
    (hq₁ : Squarefree q₁) (hq₂ : Squarefree q₂)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hown₁ : q₁.Coprime a₁) (hown₂ : q₂.Coprime a₂) :
    Nat.lcm (F * a₁ * q₁) (F * a₂ * q₂) =
      F * Nat.gcd q₁ q₂ * Nat.lcm a₁ a₂ *
        crossAuxPrimitive q₁ q₂ a₂ * crossAuxPrimitive q₂ q₁ a₁ := by
  have he₁ : q₁ = Nat.gcd q₁ q₂ * mainPrimitive q₁ q₂ :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₂)).symm
  have he₂ : q₂ = Nat.gcd q₁ q₂ * mainPrimitive q₂ q₁ := by
    rw [mainPrimitive, Nat.gcd_comm q₂ q₁]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ q₂)).symm
  calc
    _ = Nat.lcm ((F * Nat.gcd q₁ q₂) * (a₁ * mainPrimitive q₁ q₂))
        ((F * Nat.gcd q₁ q₂) * (a₂ * mainPrimitive q₂ q₁)) := by
      congr 1
      · conv_lhs => rw [he₁]
        ring
      · conv_lhs => rw [he₂]
        ring
    _ = (F * Nat.gcd q₁ q₂) *
        Nat.lcm (a₁ * mainPrimitive q₁ q₂) (a₂ * mainPrimitive q₂ q₁) :=
      Nat.lcm_mul_left _ _ _
    _ = _ := by
      rw [lcm_aux_mainPrimitive hq₁ hq₂ ha₁ ha₂ hown₁ hown₂]
      ring

end Erdos287.PairPrimeMoment
