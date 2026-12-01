import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.ZeroRounding
import Erdos287.SinglePrimeMoment.Finite
import Erdos287.SinglePrimeMoment.Support
import Erdos287.SinglePrimeMoment.LogWeight
import Erdos287.ClassicalDI.KernelData.Core
import Erdos287.ZeroMomentMellin

namespace Erdos287.ClassicalDI.Moments145.Analytic.Single

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic
open KernelData.Coefficients

theorem support_coordinate_le {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : d ∈ (KernelData.Coefficients.coefficients k h δ N hh hN).support) (i : Fin k) :
    (d i : ℝ) ≤ N ^ δ := by
  obtain ⟨hpos, hprod⟩ := KernelData.Coefficients.coefficients_support hh hN hd
  apply le_trans _ hprod
  exact_mod_cast Finset.single_le_prod (fun j _ ↦ hpos j) (Finset.mem_univ i)

theorem marked_divisor_eq_one {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : d ∈ (KernelData.Coefficients.coefficients k h δ N hh hN).support) (i : Fin k)
    {p : ℕ} (hp : p.Prime) (hpN : N ^ δ < p) (hdi : d i ∣ p) : d i = 1 := by
  rcases (Nat.dvd_prime hp).mp hdi with hi | hi
  · exact hi
  · have hle := support_coordinate_le hh hN hd i
    rw [hi] at hle
    exact (not_le_of_gt hpN hle).elim

theorem marked_pair_eq_one {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d e : Fin k → ℕ} (hd : d ∈ (KernelData.Coefficients.coefficients k h δ N hh hN).support)
    (he : e ∈ (KernelData.Coefficients.coefficients k h δ N hh hN).support) (i : Fin k)
    {p : ℕ} (hp : p.Prime) (hpN : N ^ δ < p) (hde : Nat.lcm (d i) (e i) ∣ p) :
    d i = 1 ∧ e i = 1 :=
  ⟨marked_divisor_eq_one hh hN hd i hp hpN ((Nat.dvd_lcm_left _ _).trans hde),
    marked_divisor_eq_one hh hN he i hp hpN ((Nat.dvd_lcm_right _ _).trans hde)⟩


end

end Erdos287.ClassicalDI.Moments145.Analytic.Single
