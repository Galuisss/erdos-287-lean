import Erdos287.ClassicalDI.Parameters

namespace Erdos287.ClassicalDI.KernelData

/-- The dimension controlling the quantitative smoothing order. -/
class Profile where
  dimension : ℕ

instance actualProfile : Profile := ⟨sieveDimension⟩

end Erdos287.ClassicalDI.KernelData
