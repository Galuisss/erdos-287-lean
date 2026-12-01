import Erdos287.MaassPoincare.KloostermanPhase
import Erdos287.Kloosterman

namespace Erdos287.MaassPoincare

/-- The geometric Fourier-phase sum is exactly the project's complete Kloosterman sum. -/
lemma kloostermanSum_eq_project (q : ℕ) [NeZero q] (m n : ℤ) :
    kloostermanSum q m n = Kloosterman.sum q (m : ZMod q) (n : ZMod q) := rfl

end Erdos287.MaassPoincare
