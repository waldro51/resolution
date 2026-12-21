module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInMembership

@[expose] public section

section CoefficientsInIntegralClosure

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
open scoped Pointwise
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def CoeffsInIntegralClosure {σ : Type} (R : Subalgebra k K) (τ : K → MvPowerSeries σ K) (M : Submodule R K) : Prop :=
  ∀ f ∈ M, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (M : Set K)) (τ f)

theorem spanIn_integralClosureIdeal (hIcl : IntegralClosureProperties k) {R : Subalgebra k K} {S : Set K} : spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S :=
  hIcl.span.1

theorem coeffsInIntegralClosure_span (hIcl : IntegralClosureProperties k) (hKeep : PreservationProperties k) {σ : Type} {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} {S : Set K}
    (hK : Preserves τ R) (h : ∀ f ∈ S, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) (τ f)) : CoeffsInIntegralClosure R τ (Submodule.span R S) := by
  intro f hf
  have e : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S : Submodule R K) : Set K) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S := hIcl.span.2.1
  rw [e]
  have := hKeep.kspan τ hK (T := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) (fun g hg => by rw [spanIn_integralClosureIdeal hIcl]; exact h g hg) f hf
  rwa [spanIn_integralClosureIdeal hIcl] at this

theorem coeffsInIntegralClosure_mul (hIcl : IntegralClosureProperties k) (hKeep : PreservationProperties k) {σ : Type} {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} {M N : Submodule R K}
    (hK : Preserves τ R) (hM : CoeffsInIntegralClosure R τ M) (hN : CoeffsInIntegralClosure R τ N) : CoeffsInIntegralClosure R τ (M * N) := by
  classical
  have hMN : M * N = Submodule.span R ((M : Set K) * (N : Set K)) := by
    rw [← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq]
  intro f hf
  rw [hMN] at hf
  have := hKeep.kspan τ hK (T := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K))
    (S := (M : Set K) * (N : Set K)) ?_ f hf
  · rwa [spanIn_integralClosureIdeal hIcl] at this
  intro g hg d
  obtain ⟨a, ha, b, hb, rfl⟩ := hg
  rw [spanIn_integralClosureIdeal hIcl, map_mul, MvPowerSeries.coeff_mul]
  have e2 : ((Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K)) : Submodule R K) : Set K)
      = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K) := spanIn_integralClosureIdeal hIcl
  rw [← e2]
  refine Submodule.sum_mem _ (fun p _ => Submodule.subset_span ?_)
  have h1 := hIcl.mul (hM a ha p.1) (hN b hb p.2)
  rwa [Submodule.span_eq, Submodule.span_eq] at h1

theorem coeffsInIntegralClosure_one (hIcl : IntegralClosureProperties k) {σ : Type} {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} (hK : Preserves τ R) :
    CoeffsInIntegralClosure R τ 1 := by
  intro f hf d
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp hf
  have h1 : coeff d (τ (algebraMap R K y)) ∈ R := hK _ y.2 d
  have h2 : ((Submodule.span R ((1 : Submodule R K) : Set K) : Submodule R K) : Set K)
      ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((1 : Submodule R K) : Set K) := hIcl.span.2.2.1
  rw [Submodule.span_eq] at h2
  exact h2 (Submodule.mem_one.mpr ⟨⟨_, h1⟩, rfl⟩)

theorem coeffsInIntegralClosure_pow (hIcl : IntegralClosureProperties k) (hKeep : PreservationProperties k) {σ : Type} {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} {M : Submodule R K}
    (hK : Preserves τ R) (hM : CoeffsInIntegralClosure R τ M) : ∀ n : ℕ, CoeffsInIntegralClosure R τ (M ^ n)
  | 0 => by rw [pow_zero]; exact coeffsInIntegralClosure_one hIcl hK
  | n + 1 => by rw [pow_succ]; exact coeffsInIntegralClosure_mul hIcl hKeep hK (coeffsInIntegralClosure_pow hIcl hKeep hK hM n) hM

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting

end CoefficientsInIntegralClosure

section StabilityUnderIdealOperations

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
open scoped Pointwise
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulIdeal_eq_span_mul_span (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  show spanIn R _ = _
  unfold spanIn
  congr 2
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

end

variable (k : Type u) [Field k]

theorem stableUnderIdealOps (hChF : ChainProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hKeep : PreservationProperties k) (hIcl : IntegralClosureProperties k) (hIdealSheaf : IdealSheafProperties k) :
    CubeVariables.ResolutionPredicates.StableUnderIdealOps k := by
  intro K _ _ j F c
  have hX := hModel.self F
  have hXX := isOpenIn_self hVar F.var
  have hkeep : ∀ R ∈ F.X, ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, Preserves p.τ R := fun R hR m hm p hp =>
    (hChF.mapsCoeffsInto_of_isMember c F.var F.inv hR (Or.inr ⟨m, hm, hp⟩)).1
  refine ⟨⟨hX.2, fun m hm R hR p hp f hf => ?_⟩, fun I J hI hJ => ?_⟩
  · have h0 := c.πst m hm R hR p hp
    rw [hIdealSheaf.pull_self F.var F.idl hR] at h0
    exact h0 f hf
  have hq := hModel.qops hX.1 hXX hI.1 hJ.1
  have hCoeffsIntegralOverI : ∀ m ∈ c.M, ∀ R ∈ F.X, ∀ p ∈ m.presentationsAt R, CoeffsInIntegralClosure R p.τ (Submodule.span R (I R)) :=
    fun m hm R hR p hp => coeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) (hI.2 m hm R hR p hp)
  have hPJ : ∀ m ∈ c.M, ∀ R ∈ F.X, ∀ p ∈ m.presentationsAt R, CoeffsInIntegralClosure R p.τ (Submodule.span R (J R)) :=
    fun m hm R hR p hp => coeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) (hJ.2 m hm R hR p hp)
  refine ⟨⟨hq.2.1, fun m hm R hR p hp f hf => ?_⟩, ⟨hq.1, fun m hm R hR p hp f hf => ?_⟩,
    fun n => ⟨hq.2.2.1 n, fun m hm R hR p hp f hf => ?_⟩⟩
  · refine coeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) ?_ f hf
    have hsub : ∀ S : Set K, S ⊆ I R ∪ J R → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R ∪ J R) := fun S hS =>
      hIcl.mono le_rfl (fun x hx => hIcl.span.2.2.1 (Submodule.subset_span (hS hx)))
    rintro g (hg | hg) d
    · exact hsub _ Set.subset_union_left (hI.2 m hm R hR p hp g hg d)
    · exact hsub _ Set.subset_union_right (hJ.2 m hm R hR p hp g hg d)
  · rw [mulIdeal_eq_span_mul_span] at hf ⊢
    exact coeffsInIntegralClosure_mul hIcl hKeep (hkeep R hR m hm p hp) (hCoeffsIntegralOverI m hm R hR p hp) (hPJ m hm R hR p hp) f hf
  · exact coeffsInIntegralClosure_pow hIcl hKeep (hkeep R hR m hm p hp) (hCoeffsIntegralOverI m hm R hR p hp) n f hf

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting

end StabilityUnderIdealOperations
