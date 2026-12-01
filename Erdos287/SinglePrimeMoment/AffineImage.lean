import Erdos287.SinglePrimeMoment.CRT

namespace Erdos287.SinglePrimeMoment

noncomputable section

open Finset

theorem affine_progression_image (a Q r L R : ℕ) (ha : 0 < a) :
    ((Ioc L R).filter fun n ↦ n ≡ r [MOD Q]).image (fun n ↦ a * n + 1) =
      (Ioc (a * L + 1) (a * R + 1)).filter fun p ↦ p ≡ a * r + 1 [MOD a * Q] := by
  classical
  ext p
  simp only [mem_image, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨n, ⟨⟨hnL, hnR⟩, hn⟩, rfl⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, (affine_modEq_iff a Q n r ha).mpr hn⟩
  · rintro ⟨⟨hpL, hpR⟩, hp⟩
    have hp1 : 1 ≤ p := by omega
    have hpa : p ≡ 1 [MOD a] := by
      have ht := hp.of_dvd (dvd_mul_right a Q)
      exact ht.trans ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a r)).add_right 1)
    have hdiv : a ∣ p - 1 := by
      exact Nat.modEq_zero_iff_dvd.mp (hpa.sub_right hp1 le_rfl)
    let n := (p - 1) / a
    have hn : a * n + 1 = p := by
      rw [Nat.mul_div_cancel' hdiv, Nat.sub_add_cancel hp1]
    refine ⟨n, ⟨⟨?_, ?_⟩, ?_⟩, hn⟩
    · nlinarith
    · nlinarith
    · exact (affine_modEq_iff a Q n r ha).mp (hn ▸ hp)

theorem affine_progression_prime_sum (a Q r L R : ℕ) (ha : 0 < a) (f : ℕ → ℝ) :
    ∑ n ∈ (Ioc L R).filter (fun n ↦ n ≡ r [MOD Q]),
        (if (a * n + 1).Prime then f (a * n + 1) else 0) =
      ∑ p ∈ (Ioc (a * L + 1) (a * R + 1)).filter
        (fun p ↦ p ≡ a * r + 1 [MOD a * Q]), (if p.Prime then f p else 0) := by
  classical
  rw [← affine_progression_image a Q r L R ha, sum_image]
  intro n _ m _ hnm
  nlinarith

end

end Erdos287.SinglePrimeMoment
