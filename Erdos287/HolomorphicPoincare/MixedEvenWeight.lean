import Erdos287.HolomorphicPoincare.MixedEndpointFourier
import Erdos287.HolomorphicPoincare.MixedBesselTrace
import Erdos287.HolomorphicPoincare.EvenWeight

/-! The complete native mixed-cusp Fourier trace at every even weight at least two. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve

set_option backward.isDefEq.respectTransparency false

theorem qCoefficient_evenWeightCuspTranslate_bessel_trace {u v k n m : ℕ} [NeZero (u * v)] (A : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (cuspTranslate A (by omega) (evenWeightCuspForm (N := u * v) hk hn)) m =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m * traceKernel (2 * k) n m (mixedRealModulus q) := by
  by_cases h : k = 1
  · subst k
    change qCoefficient (cuspTranslate A (by omega) (weightTwoCuspForm (N := u * v) hn)) m = _
    exact qCoefficient_weightTwo_cuspTranslate_bessel_trace A hu hv hn hm
  · rw [evenWeightCuspForm, dif_neg h]
    exact qCoefficient_cuspTranslate_bessel_trace A hu hv (by omega) hn hm

end
end Erdos287.HolomorphicPoincare
