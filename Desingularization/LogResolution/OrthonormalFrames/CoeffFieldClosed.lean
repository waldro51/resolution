import Desingularization.LogResolution.OrthonormalFrames.MinpolyCoeffTateAlgebra
open scoped NNReal Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma isClosed_coeffField (T : UltrametricSetting p η n n' j) : IsClosed (T.K' : Set P) := by
  haveI : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
  exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
