module

public import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IdentityPrinciple

@[expose] public section

section HenselizationPresentation

universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

theorem memHenselizationIsPresented {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] : IdentityPrinciple.MemHenselizationIsPresented.{u} k Ω := by
  intro κ B hB z hz
  obtain ⟨U, z₀, h1, h2, h3, h4⟩ := RelativeHenselization.exists_finset_of_mem_localHenselizationOver κ B hB z hz
  refine ⟨U, z₀, h1, h2, h3, ?_⟩
  intro A hU hz₀ hκA hκ _ _
  exact h4 A hU hz₀ hκA hκ

end Desingularization.LogResolution.AdditiveWords

end HenselizationPresentation

section RingHomOfPresentedFunctions

universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

theorem existsRingHomOfPresentedFunctions {k Ω : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] : IdentityPrinciple.ExistsRingHomOfPresentedFunctions.{u} k Ω := fun κ A hA hI g S hl hκ hHs χ hχ =>
  RelativeHenselization.exists_algHom_adjoin_of_eval_eq_zero κ A hA hI.1 hI.2.1 hI.2.2 g S hl hκ hHs χ hχ

end Desingularization.LogResolution.AdditiveWords

end RingHomOfPresentedFunctions
