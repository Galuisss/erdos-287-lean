import Erdos287.ClassicalDI.SieveModel.JointProduct

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset

theorem divisorPolynomial_eq_divisor_sum (rho : ℕ →₀ ℝ) {m : ℕ} (hm : m ≠ 0) :
    divisorPolynomial rho m = ∑ d ∈ m.divisors, rho d := by
  classical
  have he : (∑ d ∈ m.divisors, rho d) = ∑ d ∈ m.divisors with d ∈ rho.support, rho d :=
    (sum_filter_of_ne (fun d _ hne => Finsupp.mem_support_iff.mpr hne)).symm
  rw [he]
  unfold divisorPolynomial
  apply sum_congr _ (fun d hd => rfl)
  ext d
  constructor
  · intro hd
    obtain ⟨hs, hdvd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hm⟩, hs⟩
  · intro hd
    obtain ⟨hdvd, hs⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hs, (Nat.mem_divisors.mp hdvd).1⟩

end

end Erdos287.ClassicalDI.SieveModel
