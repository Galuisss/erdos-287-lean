import Erdos287.MaassPoincare.Gram
import Erdos287.MaassPoincare.KloostermanBridge

namespace Erdos287.MaassPoincare

open scoped ComplexConjugate

/-- The true quotient Gram formula expressed in the project's existing all-modulus Kloosterman sum. -/
lemma poincareL2_inner_geometric_kloosterman {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (poincareL2 hN m hψ hc hψcut) (poincareL2 hN n hφ hb hφcut) =
      (if n = m then diagonalGram φ ψ else 0) +
        ∑ q ∈ activeModuliFinset N hb hc,
          conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * modulusGram n m φ ψ q.val := by
  simpa only [kloostermanSum_eq_project] using
    poincareL2_inner_geometric hN n m hφ hψ hb hc hφcut hψcut

end Erdos287.MaassPoincare
