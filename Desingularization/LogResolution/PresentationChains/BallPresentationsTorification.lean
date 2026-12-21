module

public import Desingularization.LogResolution.PresentationChains.LogBlowupProperties
public import Desingularization.LocalUniformization.ResolutionAndUniformization

@[expose] public section

open MvPowerSeries
namespace Desingularization.LogResolution.BallPresentations
universe u
variable (k : Type u) [Field k]

section
variable {k} {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

def pullAlong (i : K →ₐ[k] K') (V : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K' :=
  fun R' => Desingularization.LogRegularModels.spanIn R' {g | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ ∃ f ∈ J R, g = i f}

def Induces (R₀ : Subalgebra k K) (ρ : R₀ →ₐ[k] K') (p : Presentation k K) (p' : Presentation k K') : Prop :=
  ∃ h : p'.N = p.N, (∀ a, p'.ε a = p.ε (Fin.cast h a)) ∧ (∃ hT : p.T ∈ R₀, p'.T = ρ ⟨p.T, hT⟩) ∧
    ∀ f : R₀, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain (finCongr h) d) (p.τ f) ∈ R₀,
      coeff d (p'.τ (ρ f)) = ρ ⟨_, hf⟩

end
end Desingularization.LogResolution.BallPresentations
