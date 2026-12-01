import Erdos287.Kloosterman.CRT

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def combinedFourierFrequency (U V : ℕ) (a : ZMod U) (b : ZMod V) : ℤ :=
  -(V : ℤ) * a.val - (U : ℤ) * b.val

theorem completeKloosterman_frequency_congr (q : ℕ) [NeZero q]
    (a : ZMod q) (d e : ℤ) (hde : (d : ZMod q) = (e : ZMod q)) :
    Kloosterman.completeKloosterman q a d = Kloosterman.completeKloosterman q a e := by
  unfold Kloosterman.completeKloosterman Kloosterman.reciprocalPhase
  simp only [hde]

theorem completeKloosterman_fourier_crt (U V : ℕ) [NeZero U] [NeZero V]
    (hUV : U.Coprime V) (a : ZMod U) (b : ZMod V) (d : ℤ) :
    Kloosterman.completeKloosterman U (-a) (d * U.gcdB V) *
      Kloosterman.completeKloosterman V (-b) (d * U.gcdA V) =
      Kloosterman.completeKloosterman (U * V)
        (combinedFourierFrequency U V a b : ZMod (U * V)) d := by
  have hbez : (U : ℤ) * U.gcdA V + (V : ℤ) * U.gcdB V = 1 := by
    have he := Nat.gcd_eq_gcd_ab U V
    rw [hUV.gcd_eq_one] at he
    exact_mod_cast he.symm
  have hU := congrArg (fun x : ℤ ↦ (x : ZMod U)) hbez
  have hV := congrArg (fun x : ℤ ↦ (x : ZMod V)) hbez
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add, Int.cast_one] at hU
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, Int.cast_one] at hV
  have ha : ((combinedFourierFrequency U V a b * U.gcdB V : ℤ) : ZMod U) = -a := by
    calc
      _ = -a * ((V : ZMod U) * (U.gcdB V : ZMod U)) := by
        simp only [combinedFourierFrequency, Int.cast_mul, Int.cast_sub, Int.cast_neg,
          Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, ZMod.natCast_zmod_val]
        ring
      _ = _ := by rw [hU, mul_one]
  have hb : ((combinedFourierFrequency U V a b * U.gcdA V : ℤ) : ZMod V) = -b := by
    calc
      _ = -b * ((U : ZMod V) * (U.gcdA V : ZMod V)) := by
        simp only [combinedFourierFrequency, Int.cast_mul, Int.cast_sub, Int.cast_neg,
          Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_sub, ZMod.natCast_zmod_val]
        ring
      _ = _ := by rw [hV, mul_one]
  have he := Kloosterman.completeKloosterman_crt U V hUV (combinedFourierFrequency U V a b) d
  rw [ha, hb] at he
  exact he.symm

theorem completeKloosterman_fourier_crt_of_congr (U V : ℕ) [NeZero U] [NeZero V]
    (hUV : U.Coprime V) (a : ZMod U) (b : ZMod V) (d d₁ d₂ : ℤ)
    (h₁ : (d₁ : ZMod U) = ((d * U.gcdB V : ℤ) : ZMod U))
    (h₂ : (d₂ : ZMod V) = ((d * U.gcdA V : ℤ) : ZMod V)) :
    Kloosterman.completeKloosterman U (-a) d₁ * Kloosterman.completeKloosterman V (-b) d₂ =
      Kloosterman.completeKloosterman (U * V)
        (combinedFourierFrequency U V a b : ZMod (U * V)) d := by
  rw [completeKloosterman_frequency_congr U (-a) d₁ (d * U.gcdB V) h₁,
    completeKloosterman_frequency_congr V (-b) d₂ (d * U.gcdA V) h₂]
  exact completeKloosterman_fourier_crt U V hUV a b d

end

end Erdos287.PairPrimeMoment
