module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints

@[expose] public section

section StrictStability

section StrictStabilityFamilies

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

lemma le_of_mem_spec {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma isPoint_of_mem (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {R : Subalgebra k K}
    (hW : IsNormalSeparatedVariety W) (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hR : R ∈ W) : IsLocalSubalgebra R :=
  (hB.pt (isPoint_of_mem hV hW hR)).1

lemma isOpenIn_self (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

lemma subset_spanIn {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} :
    I ⊆ spanIn R I := fun _ hx => Submodule.subset_span hx

lemma subset_integralClosureIdeal (hI : IntegralClosureProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} :
    I ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := fun _ hx => hI.span.2.2.1 (subset_spanIn hx)

theorem isMember_of_le_of_isLocalSubalgebra (hB : SubalgebraSpecProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R R' p}, IsNormalSeparatedVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsMember c R p → IsMember c R' p := by
  intro K _ _ j F V c R R' p _ _ hR' hle hm
  rcases hm with h | ⟨m, hm, i, hpi, R₀, hR₀, hdom⟩
  · exact Or.inl h
  · obtain ⟨R₁, ⟨h1, h2⟩, -⟩ := hB.centre hR' (le_trans (le_of_mem_spec hR₀) (le_trans hdom.1 hle))
    exact Or.inr ⟨m, hm, i, hpi, R₁, h1, h2⟩

theorem isStrictlyStable_iff_forall_families (hT : TorusPresentationProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.StrictlyStabilizesIdeal W J) := by
  intro K _ _ j F V c W J _ hG
  constructor
  · rintro ⟨hJ, hk⟩
    refine ⟨⟨hJ, (hT.invIdl_iff c.isTor hG hJ).2 fun R hR => hk R hR _ (Or.inl rfl),
      fun m hm R hR p hp f hf d => ?_⟩, fun m hm R hR p hp => hk R hR p (Or.inr ⟨m, hm, hp⟩)⟩
    exact subset_integralClosureIdeal hI (hk R hR p (Or.inr ⟨m, hm, hp⟩) f hf d)
  · rintro ⟨⟨hJ, hG', -⟩, hs⟩
    refine ⟨hJ, fun R hR p hp => ?_⟩
    rcases hp with rfl | ⟨m, hm, hp⟩
    · exact (hT.invIdl_iff c.isTor hG hJ).1 hG' R hR
    · exact hs m hm R hR p hp

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability

end StrictStabilityFamilies

section IntegralClosureIdealCoeffs

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

lemma hasCoeffsIn_mul_submodule {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {P P' Q Q' : Submodule R K}
    (h1 : ∀ f ∈ P, HasCoeffsIn (Q : Set K) (τ f)) (h2 : ∀ f ∈ P', HasCoeffsIn (Q' : Set K) (τ f)) :
    ∀ f ∈ P * P', HasCoeffsIn ((Q * Q' : Submodule R K) : Set K) (τ f) := by
  classical
  intro f hf
  refine Submodule.mul_induction_on (C := fun f => HasCoeffsIn ((Q * Q' : Submodule R K) : Set K) (τ f)) hf ?_ ?_
  · intro m hm n hn d
    rw [map_mul, MvPowerSeries.coeff_mul]
    exact Submodule.sum_mem _ fun e _ => Submodule.mul_mem_mul (h1 m hm e.1) (h2 n hn e.2)
  · intro x y hx hy d
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx d) (hy d)

lemma mulIdeal_apply_eq_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  show ((Submodule.span R _ : Submodule R K) : Set K) = _
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor <;> rintro ⟨a, ha, b, hb, h⟩ <;> exact ⟨a, ha, b, hb, h.symm⟩

lemma span_integralClosureIdeal_mul_subset (hI : IntegralClosureProperties k) {R : Subalgebra k K} {S S' : Set K} :
    ((Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) * Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S') : Submodule R K) : Set K) ⊆
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S * Submodule.span R S' : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  intro x hx
  have hsub : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S' ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S * Submodule.span R S' : Submodule R K) : Set K) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hI.mul ha hb
  rw [← hI.span.1]
  exact Submodule.span_mono hsub hx

lemma mem_one_submodule_iff {R : Subalgebra k K} {x : K} : x ∈ (1 : Submodule R K) ↔ x ∈ R := by
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

lemma hasCoeffsIn_pow_of_preserves {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {P : Submodule R K}
    (hR : Preserves τ R) (hP : ∀ f ∈ P, HasCoeffsIn (P : Set K) (τ f)) :
    ∀ n : ℕ, ∀ f ∈ P ^ n, HasCoeffsIn ((P ^ n : Submodule R K) : Set K) (τ f) := by
  intro n
  induction n with
  | zero =>
    intro f hf d
    rw [pow_zero] at hf ⊢
    exact mem_one_submodule_iff.2 (hR f (mem_one_submodule_iff.1 hf) d)
  | succ n ih =>
    rw [pow_succ]
    exact hasCoeffsIn_mul_submodule τ ih hP

lemma hasCoeffsIn_integralClosureIdeal_pow (hI : IntegralClosureProperties k) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {S : Set K}
    (hR : Preserves τ R) (hP : ∀ f ∈ Submodule.span R S, HasCoeffsIn (Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S) : Set K) (τ f)) :
    ∀ n : ℕ, ∀ f ∈ Submodule.span R S ^ n,
      HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S ^ n : Submodule R K) : Set K)) (τ f) := by
  intro n
  induction n with
  | zero =>
    intro f hf d
    rw [pow_zero] at hf ⊢
    exact subset_integralClosureIdeal hI (mem_one_submodule_iff.2 (hR f (mem_one_submodule_iff.1 hf) d))
  | succ n ih =>
    intro f hf d
    rw [pow_succ] at hf ⊢
    have ih' : ∀ f ∈ Submodule.span R S ^ n, HasCoeffsIn
        (Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R S ^ n : Submodule R K) : Set K)) : Set K) (τ f) := by
      intro f hf d
      show _ ∈ spanIn R _
      rw [hI.span.1]
      exact ih f hf d
    have := span_integralClosureIdeal_mul_subset hI (R := R) (S := ((Submodule.span R S ^ n : Submodule R K) : Set K)) (S' := S)
      (hasCoeffsIn_mul_submodule τ ih' hP f hf d)
    rwa [Submodule.span_eq] at this
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability

end IntegralClosureIdealCoeffs

section IntegralClosureStability

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem isStrictlyStable_integralClosureIdeal_and_radicalIdeal_of_isStable (hT : TorusPresentationProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) ∧ IsStrictlyStable c W (radicalIdeal J) := by
  intro K _ _ j F V c W J hW hG he hinv
  obtain ⟨hJ, hGJ, hst⟩ := hinv
  have hcoef : ∀ R ∈ W, ∀ p, IsMember c R p → ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) (p.τ f) := by
    intro R hR p hp f hf
    rcases hp with rfl | ⟨m, hm, hp⟩
    · have := ((hT.invIdl_iff c.isTor hG hJ).1 hGJ R hR) f hf
      exact fun d => subset_integralClosureIdeal hI (this d)
    · exact hst m hm R hR p hp f hf
  have hsub : ∀ R ∈ W, J R ⊆ R := fun R hR => (hId.at_pt (isOpenIn_self hV hW) hJ hR).1
  refine ⟨⟨hI.idl hJ, fun R hR p hp => ?_⟩, ⟨(hId.ops hJ hJ).2.2.2.1, fun R hR p hp => ?_⟩⟩
  · have hpt := hB.pt (isPoint_of_mem hV hW hR)
    exact hK.kicl p.τ hpt.2.2.2.1 hpt.2.1 (he R hR p hp) (hsub R hR) (hcoef R hR p hp)
  · have hpt := hB.pt (isPoint_of_mem hV hW hR)
    exact hK.krad p.τ (he R hR p hp) (hsub R hR)
      fun f hf d => hI.sub hpt.2.1 (hsub R hR) (hcoef R hR p hp f hf d)

theorem isStable_and_isStrictlyStable_add_mul_pow_of_isEquivariant (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W I J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (addIdeal I J) ∧ IsStable c W (mulIdeal I J) ∧ ∀ n, IsStable c W (powIdeal I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (addIdeal I J) ∧ IsStrictlyStable c W (mulIdeal I J) ∧ ∀ n, IsStrictlyStable c W (powIdeal I n)) := by
  intro K _ _ j F V c W I J _ _ he
  constructor
  · rintro ⟨hI1, hI2, hI3⟩ ⟨hJ1, hJ2, hJ3⟩
    obtain ⟨hm1, ha1, hp1, -, -⟩ := hId.ops hI1 hJ1
    obtain ⟨hm2, ha2, hp2, -, -⟩ := hId.ops_inv hI1 hI2 hJ2
    have kR : ∀ m ∈ c.M, ∀ R ∈ W, ∀ p ∈ m.presentationsAt R, Preserves p.τ R :=
      fun m hm R hR p hp => he R hR p (Or.inr ⟨m, hm, hp⟩)
    have hsp : ∀ X : IdealSheaf k K, (∀ m ∈ c.M, m.StabilizesIdeal W X) → ∀ m ∈ c.M, ∀ R ∈ W, ∀ p ∈ m.presentationsAt R,
        ∀ f ∈ Submodule.span R (X R), HasCoeffsIn (Submodule.span R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (X R)) : Set K) (p.τ f) :=
      fun X hX m hm R hR p hp f hf => hK.kspan p.τ (kR m hm R hR p hp)
        (fun g hg d => subset_spanIn (hX m hm R hR p hp g hg d)) f hf
    refine ⟨⟨ha1, ha2, fun m hm R hR p hp f hf => ?_⟩, ⟨hm1, hm2, fun m hm R hR p hp f hf => ?_⟩,
      fun n => ⟨hp1 n, hp2 n, fun m hm R hR p hp f hf => ?_⟩⟩
    · have h := hK.kspan p.τ (kR m hm R hR p hp) (S := I R ∪ J R) (T := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R)) ?_ f hf
      · intro d
        have := h d
        rwa [show spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) from hI.span.1] at this
      · rintro g (hg | hg) d
        · have hs : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) :=
            hI.mono le_rfl (fun x hx => subset_integralClosureIdeal hI (subset_spanIn (Or.inl hx)))
          rw [show spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) from hI.span.1]
          exact hs (hI3 m hm R hR p hp g hg d)
        · have hs : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) :=
            hI.mono le_rfl (fun x hx => subset_integralClosureIdeal hI (subset_spanIn (Or.inr hx)))
          rw [show spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (addIdeal I J R) from hI.span.1]
          exact hs (hJ3 m hm R hR p hp g hg d)
    · intro d
      rw [mulIdeal_apply_eq_span_mul] at hf ⊢
      exact span_integralClosureIdeal_mul_subset hI (hasCoeffsIn_mul_submodule p.τ (hsp I hI3 m hm R hR p hp) (hsp J hJ3 m hm R hR p hp) f hf d)
    · exact hasCoeffsIn_integralClosureIdeal_pow hI p.τ (kR m hm R hR p hp) (hsp I hI3 m hm R hR p hp) n f hf
  · rintro ⟨hI1, hIk⟩ ⟨hJ1, hJk⟩
    obtain ⟨hm1, ha1, hp1, -, -⟩ := hId.ops hI1 hJ1
    have hsp : ∀ X : IdealSheaf k K, (∀ R ∈ W, ∀ p, IsMember c R p → Preserves p.τ (X R)) → ∀ R ∈ W, ∀ p, IsMember c R p →
        ∀ f ∈ Submodule.span R (X R), HasCoeffsIn (Submodule.span R (X R) : Set K) (p.τ f) :=
      fun X hX R hR p hp f hf => hK.kspan p.τ (he R hR p hp)
        (fun g hg d => subset_spanIn (hX R hR p hp g hg d)) f hf
    refine ⟨⟨ha1, fun R hR p hp => ?_⟩, ⟨hm1, fun R hR p hp => ?_⟩, fun n => ⟨hp1 n, fun R hR p hp => ?_⟩⟩
    · refine hK.kspan p.τ (he R hR p hp) (S := I R ∪ J R) (T := I R ∪ J R) ?_
      rintro g (hg | hg) d
      · exact subset_spanIn (Or.inl (hIk R hR p hp g hg d))
      · exact subset_spanIn (Or.inr (hJk R hR p hp g hg d))
    · intro f hf d
      rw [mulIdeal_apply_eq_span_mul] at hf ⊢
      exact hasCoeffsIn_mul_submodule p.τ (hsp I hIk R hR p hp) (hsp J hJk R hR p hp) f hf d
    · intro f hf d
      exact hasCoeffsIn_pow_of_preserves p.τ (he R hR p hp) (hsp I hIk R hR p hp) n f hf d

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability

end IntegralClosureStability

section MonomialIdealStability

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

lemma mem_presentationsAt_of_dominates (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V)
    (hVv : IsNormalSeparatedVariety V) {R R' : Subalgebra k K} {p : LocalPresentation k K} (hR : R ∈ V) (hR' : IsLocalSubalgebra R')
    (hdom : Dominates R' R) (hp : p ∈ m.presentationsAt R') : p ∈ m.presentationsAt R := by
  obtain ⟨i, hpi, R₀, hR₀, hdom0⟩ := hp
  have hR0V : R₀ ∈ V := (m.chart i).2.1 hR₀
  have he : R = R₀ := hV.dom_eq hVv hR hR0V hR' hdom hdom0
  subst he
  exact ⟨i, hpi, R, hR₀, le_rfl, subset_rfl⟩

lemma isMember_of_dominates (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}
    (c : PresentationChain F V) (hVv : IsNormalSeparatedVariety V) {R R' : Subalgebra k K} {p : LocalPresentation k K} (hR : R ∈ V) (hR' : IsLocalSubalgebra R')
    (hdom : Dominates R' R) (hp : IsMember c R' p) : IsMember c R p := by
  rcases hp with h | ⟨m, hm, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, mem_presentationsAt_of_dominates hV m hVv hR hR' hdom hp⟩

theorem isStable_pullback (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → LiesOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (pullback V J)) := by
  intro K _ _ j F V c W J hVv hGV hWv hGW hov he
  have hloc : ∀ R' ∈ W, IsLocalSubalgebra R' := fun R' hR' => isLocalSubalgebra_of_mem hB hV hWv hR'
  constructor
  · rintro ⟨hJ1, hJ2, hJ3⟩
    obtain ⟨h1, -, h3⟩ := hId.pull_idl hVv (isOpenIn_self hV hWv) hov hJ1
    refine ⟨h1, h3 F.G hGV hGW hJ2, fun m hm R' hR' p hp f hf => ?_⟩
    obtain ⟨R, hR, hdom⟩ := hov R' hR'
    have hpR : p ∈ m.presentationsAt R := mem_presentationsAt_of_dominates hV m hVv hR (hloc R' hR') hdom hp
    have hpull : pullback V J R' = spanIn R' (J R) := hId.pull_at hVv hR (hloc R' hR') hdom
    rw [hpull] at hf ⊢
    have hs : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (spanIn R' (J R)) := by
      rw [hI.span.2.1]
      exact hI.mono hdom.1 (subset_integralClosureIdeal hI)
    have h := hK.kspan p.τ (he R' hR' p (Or.inr ⟨m, hm, hp⟩)) (S := J R) (T := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (spanIn R' (J R)))
      (fun g hg d => by rw [hI.span.1]; exact hs (hJ3 m hm R hR p hpR g hg d)) f hf
    intro d
    have := h d
    rwa [hI.span.1] at this
  · rintro ⟨hJ1, hJk⟩
    obtain ⟨h1, -, -⟩ := hId.pull_idl hVv (isOpenIn_self hV hWv) hov hJ1
    refine ⟨h1, fun R' hR' p hp => ?_⟩
    obtain ⟨R, hR, hdom⟩ := hov R' hR'
    have hpull : pullback V J R' = spanIn R' (J R) := hId.pull_at hVv hR (hloc R' hR') hdom
    have hpR : IsMember c R p := isMember_of_dominates hV c hVv hR (hloc R' hR') hdom hp
    intro f hf
    rw [hpull] at hf ⊢
    exact hK.kspan p.τ (he R' hR' p hp) (S := J R) (T := J R)
      (fun g hg d => subset_spanIn (hJk R hR p hpR g hg d)) f hf

theorem isStrictlyStable_extendFromOpen_of_isStrictlyStable (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hCh : ChainProperties k) (hCG : ClosureExtensionOfIdeal k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {V' J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (extendFromOpen V' J) := by
  intro K _ _ j F V c V' J hVv hGV hV'v hs
  obtain ⟨hJ1, hJk⟩ := hs
  refine ⟨(hCG hVv hV'v hJ1).1, fun R hR p hp f hf d => ⟨(hCh.mapsCoeffsInto_of_isMember c hVv hGV hR hp).1 f hf.1 d, fun R' hR' hle => ?_⟩⟩
  have hp' := isMember_of_le_of_isLocalSubalgebra hB c hVv hR (isLocalSubalgebra_of_mem hB hV hV'v hR') hle hp
  exact hJk R' hR' p hp' f (hf.2 R' hR' hle) d

theorem isStrictlyStable_of_isCoherentIdeal_of_isMonomialIdeal (hV : VarietyProperties k) (hK : PreservationProperties k) (hM : ModelProperties k) (hCh : ChainProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ V₁ J, IsOpenIn V₁ V → IsCoherentIdeal V₁ J → (∀ R ∈ V₁, IsMonomialIdeal (pullback F.X F.π) J R) → IsStrictlyStable c V₁ J := by
  intro K _ _ j F V W c hW hVW hGV V₁ J hV1 hJ hmono
  refine ⟨hJ, fun R hR p hp => ?_⟩
  have hRV : R ∈ V := hV1.1 hR
  have hVv : IsNormalSeparatedVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨R, hRV⟩
  have hkR : Preserves p.τ R := (hCh.mapsCoeffsInto_of_isMember c hVv hGV hRV hp).1
  have hsc := ((hCh.pi c hW hVW hGV).2 R hRV p hp).2
  have hJR : J R = spanIn R (J R ∩ monomials (pullback F.X F.π) R) := hmono R hR
  intro f hf
  rw [hJR] at hf ⊢
  refine hK.kspan p.τ hkR (S := J R ∩ monomials (pullback F.X F.π) R) (T := J R ∩ monomials (pullback F.X F.π) R) ?_ f hf
  rintro g ⟨hgJ, hgM⟩ d
  obtain ⟨u, hu, -, hτ⟩ := hsc g hgM
  rw [hτ, coeff_C_mul]
  have hmem : g ∈ Submodule.span R (J R ∩ monomials (pullback F.X F.π) R) := Submodule.subset_span ⟨hgJ, hgM⟩
  have := Submodule.smul_mem (Submodule.span R (J R ∩ monomials (pullback F.X F.π) R)) (⟨coeff d u, hu d⟩ : R) hmem
  show _ ∈ Submodule.span R _
  convert this using 1
  rw [mul_comm]
  rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability

end MonomialIdealStability

section StrictStability

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStrictlyStable_iff_isStable_and_strictlyStabilizesIdeal (hT : TorusPresentationProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.StrictlyStabilizesIdeal W J) :=
  isStrictlyStable_iff_forall_families hT hI

theorem isStrictlyStable_integralClosureIdeal_and_radicalIdeal (hT : TorusPresentationProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) ∧ IsStrictlyStable c W (radicalIdeal J) :=
  isStrictlyStable_integralClosureIdeal_and_radicalIdeal_of_isStable hT hB hV hK hId hI

theorem isStable_and_isStrictlyStable_add_mul_pow (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W I J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (addIdeal I J) ∧ IsStable c W (mulIdeal I J) ∧ ∀ n, IsStable c W (powIdeal I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (addIdeal I J) ∧ IsStrictlyStable c W (mulIdeal I J) ∧ ∀ n, IsStrictlyStable c W (powIdeal I n)) :=
  isStable_and_isStrictlyStable_add_mul_pow_of_isEquivariant hK hId hI

theorem isStable_and_isStrictlyStable_pullback (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → LiesOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (pullback V J)) :=
  isStable_pullback hB hV hK hId hI

theorem isStrictlyStable_extendFromOpen (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hCh : ChainProperties k) (hCG : ClosureExtensionOfIdeal k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {V' J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (extendFromOpen V' J) :=
  isStrictlyStable_extendFromOpen_of_isStrictlyStable hB hV hCh hCG

theorem isMember_of_le (hB : SubalgebraSpecProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R R' p}, IsNormalSeparatedVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsMember c R p → IsMember c R' p :=
  isMember_of_le_of_isLocalSubalgebra hB

theorem isStrictlyStable_of_isMonomialIdeal (hV : VarietyProperties k) (hK : PreservationProperties k) (hM : ModelProperties k) (hCh : ChainProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ V₁ J, IsOpenIn V₁ V → IsCoherentIdeal V₁ J → (∀ R ∈ V₁, IsMonomialIdeal (pullback F.X F.π) J R) → IsStrictlyStable c V₁ J :=
  isStrictlyStable_of_isCoherentIdeal_of_isMonomialIdeal hV hK hM hCh

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability

end StrictStability

end StrictStability

section StableHull

section InvariantPoint

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StableHull
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPoint_of_mem (hV : VarietyProperties k) {V : BirationalSpace k K} {R : Subalgebra k K} (hv : IsNormalSeparatedVariety V) (hR : R ∈ V) :
    IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hv hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V : BirationalSpace k K} {R : Subalgebra k K} (hv : IsNormalSeparatedVariety V)
    (hR : R ∈ V) : IsLocalSubalgebra R :=
  (hB.pt (isPoint_of_mem hV hv hR)).1

theorem isOpenIn_self (hV : VarietyProperties k) {V : BirationalSpace k K} (hv : IsNormalSeparatedVariety V) : IsOpenIn V V :=
  ⟨subset_rfl, fun _ hR => hV.pt hv hR⟩

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  fun _ hx => Submodule.span_mono h hx

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ spanIn R S) :
    a * x ∈ spanIn R S := by
  have e : a * x = (⟨a, ha⟩ : R) • x := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hx

theorem isMember_of_le (hB : SubalgebraSpecProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R R' : Subalgebra k K}
    {p : LocalPresentation k K} (hR' : IsLocalSubalgebra R') (hle : R ≤ R') (hp : IsMember c R p) : IsMember c R' p := by
  rcases hp with h | ⟨m, hm, i, rfl, R₀, hR₀, hdom⟩
  · exact Or.inl h
  · refine Or.inr ⟨m, hm, i, rfl, ?_⟩
    obtain ⟨R₁, ⟨h1, h2⟩, -⟩ := hB.centre hR' ((le_of_mem_spec hB hR₀).trans (hdom.1.trans hle))
    exact ⟨R₁, h1, h2⟩

theorem hasCoeffsIn_integralClosureIdeal_of_isStable (hIc : IntegralClosureProperties k) (hT : TorusPresentationProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V)
    {J : IdealSheaf k K} (hinv : F.G.IsCoveredByGradedCharts V) (hJ : IsStable c V J) {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K}
    (hp : IsMember c R p) : ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) (p.τ f) := by
  intro f hf
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · have hk : Preserves c.tor.τ (J R) := (hT.invIdl_iff c.isTor hinv hJ.1).1 hJ.2.1 R hR
    intro d
    exact hIc.span.2.2.1 (subset_spanIn (hk f hf d))
  · exact hJ.2.2 m hm R hR p hpm f hf
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isInvariantPoint_of_radicalIn_eq_nonUnitsIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k) (hC : ChainProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J ξ}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsStable c V J → ξ ∈ V → radicalIn ξ (J ξ) = nonUnitsIn ξ →
    IsInvariantPoint c ξ := by
  intro K _ _ j F V c J ξ hv hinv hJ hξ hrad p hp
  have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hξ hp).1
  have hsub : J ξ ⊆ ξ := (hI.at_pt (isOpenIn_self hV hv) hJ.1 hξ).1
  have hN : IsNormal ξ := (hB.pt (isPoint_of_mem hV hv hξ)).2.1
  have := hK.krad p.τ hk hsub (fun f hf d => hIc.sub hN hsub (hasCoeffsIn_integralClosureIdeal_of_isStable hIc hT c hinv hJ hξ hp f hf d))
  rwa [hrad] at this

theorem one_mem_of_isGenericTranslate (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hT : TorusPresentationProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsStable c V J →
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  intro K _ _ j F V c J hv hinv hJ z hz p hp ξ hgen h1
  have hξ := (hV.gen hv hz).1 hgen.1
  have hat := hI.at_pt (isOpenIn_self hV hv) hJ.1 hz
  have hJξ : J ξ = spanIn ξ (J z) := hI.gen hv hJ.1 hz hξ.1 hξ.2
  obtain ⟨f, hfJ, hfu⟩ : ∃ f ∈ J z, IsUnitIn ξ f := by
    by_contra hcon
    push Not at hcon
    have hsub : J z ⊆ nonUnitsIn ξ := fun f hf => ⟨hξ.2 (hat.1 hf), hcon f hf⟩
    have hlocξ : IsLocalSubalgebra ξ := isLocalSubalgebra_of_mem hB hV hv hξ.1
    have h1' : (1 : K) ∈ nonUnitsIn ξ := by
      rw [← hB.nonU_add hlocξ]
      rw [hJξ] at h1
      exact spanIn_mono hsub h1
    exact h1'.2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩
  obtain ⟨d, hd⟩ := (hgen.2 f (hat.1 hfJ)).1 hfu
  have hcoef := hasCoeffsIn_integralClosureIdeal_of_isStable hIc hT c hinv hJ hz hp f hfJ d
  have hN : IsNormal z := (hB.pt (isPoint_of_mem hV hv hz)).2.1
  obtain ⟨-, n, hn⟩ := hIc.sub hN hat.1 hcoef
  have hginv : ((coeff d (p.τ f))⁻¹) ^ n ∈ z := pow_mem hd.2.2 n
  have hm := mul_mem_spanIn hginv hn
  rw [← mul_pow, inv_mul_cancel₀ hd.2.1, one_pow, hat.2.1] at hm
  exact hm

theorem isPrincipalAt_of_isGenericTranslate (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hK : PreservationProperties k) (hC : ChainProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsStrictlyStable c V J →
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → IsPrincipalAt J ξ → IsPrincipalAt J z := by
  intro K _ _ j F V c J hv hinv hJ z hz p hp ξ hgen hpr
  obtain ⟨g, hg⟩ := hpr
  have hξ := (hV.gen hv hz).1 hgen.1
  have hat := hI.at_pt (isOpenIn_self hV hv) hJ.1 hz
  have hJξ : J ξ = spanIn ξ (J z) := hI.gen hv hJ.1 hz hξ.1 hξ.2
  have hg' : spanIn ξ (J z) = spanIn ξ {g} := by rw [← hJξ]; exact hg
  obtain ⟨g', -, hg''⟩ := hK.exists_eq_span_singleton_of_isGenericTranslate p.τ p.id0 (isPoint_of_mem hV hv hz) (hC.mapsCoeffsInto_of_isMember c hv hinv hz hp).1 hgen hat.1
    hat.2.1 (hJ.2 z hz p hp) hg'
  exact ⟨g', hg''⟩

theorem isInvariantPoint_iff_isStrictlyStable_closureIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hC : ChainProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {ξ}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → ξ ∈ V → ξ ≠ ⊤ → (IsInvariantPoint c ξ ↔ IsStrictlyStable c V (GaussPointCharts.closureIdeal ξ)) := by
  intro K _ _ j F V c ξ hv hinv hξ htop
  constructor
  · intro h
    refine ⟨(hI.closure hv hξ htop).1, fun R hR p hp f hf d => ?_⟩
    simp only [GaussPointCharts.closureIdeal, Set.mem_setOf_eq] at hf ⊢
    have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hR hp).1
    exact ⟨hk f hf.1 d, fun hle => h p (isMember_of_le hB c (isLocalSubalgebra_of_mem hB hV hv hξ) hle hp) f (hf.2 hle) d⟩
  · rintro ⟨-, h⟩ p hp f hf d
    have hf' : f ∈ GaussPointCharts.closureIdeal ξ ξ := by
      simp only [GaussPointCharts.closureIdeal, Set.mem_setOf_eq]
      exact ⟨hf.1, fun _ => hf⟩
    have := h ξ hξ p hp f hf' d
    simp only [GaussPointCharts.closureIdeal, Set.mem_setOf_eq] at this
    exact this.2 le_rfl

theorem isStrictlyStable_complementIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k) (hC : ChainProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {U}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsOpenIn U V → U.Nonempty →
    (∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ U → z ∈ U) → IsStrictlyStable c V (complementIdeal V U) ∧ F.G.IsCoveredByGradedCharts U := by
  intro K _ _ j F V c U hv hinv hU hne hgen
  have hc := hI.compl hv hU hne
  have hidl : IsCoherentIdeal V (complementIdeal V U) := hc.1
  have hone : ∀ R ∈ V, (1 : K) ∈ complementIdeal V U R ↔ R ∈ U := hc.2.1
  have hkeep : ∀ R ∈ V, ∀ p, IsMember c R p → Preserves p.τ (complementIdeal V U R) := by
    intro R hR p hp f hf d
    simp only [complementIdeal, Set.mem_setOf_eq] at hf ⊢
    obtain ⟨hfR, hf'⟩ := hf
    have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hR hp).1
    refine ⟨hk f hfR d, fun R' hR' hle hnot => ?_⟩
    have hloc' := isLocalSubalgebra_of_mem hB hV hv hR'
    have hp' := isMember_of_le hB c hloc' hle hp
    have hk' := (hC.mapsCoeffsInto_of_isMember c hv hinv hR' hp').1
    obtain ⟨ξ, hξ⟩ := hK.exists_isGenericTranslate p.τ p.id0 (isPoint_of_mem hV hv hR') hk'
    have hξV := (hV.gen hv hR').1 hξ.1
    have hξU : ξ ∉ U := fun h => hnot (hgen R' hR' p hp' ξ hξ h)
    have hfξ := hf' ξ hξV.1 (hle.trans hξV.2) hξU
    exact ⟨hk' f (hle hfR) d, fun hu => hfξ.2 ((hξ.2 f (hle hfR)).2 ⟨d, hu⟩)⟩
  refine ⟨⟨hidl, hkeep⟩, ?_⟩
  have hinvI : F.G.IsHomogeneousIdeal V (complementIdeal V U) :=
    (hT.invIdl_iff c.isTor hinv hidl).2 (fun R hR => hkeep R hR c.tor (Or.inl rfl))
  have h3 : F.G.IsCoveredByGradedCharts {R ∈ V | (1 : K) ∈ complementIdeal V U R} :=
    (hI.unit_open (isOpenIn_self hV hv) hidl).2.2 F.G hinv hinvI
  have heq : {R ∈ V | (1 : K) ∈ complementIdeal V U R} = U := by
    ext R
    constructor
    · rintro ⟨hR, h1⟩
      exact (hone R hR).1 h1
    · intro hR
      exact ⟨hU.1 hR, (hone R (hU.1 hR)).2 hR⟩
  rwa [heq] at h3

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StableHull

end InvariantPoint

section StableHull

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StableHull
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def stableHull {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) (J : IdealSheaf k K) : IdealSheaf k K :=
  fun R => {f | ∃ l, c.IsPresentationWordAt R l ∧ f ∈ coeffSpan R (wordExpansion l).τ (J R)}

theorem isConstantCoeffSection_wordExpansion (hA : PowerSeriesMapProperties k) (l : List (LocalPresentation k K)) : IsConstantCoeffSection (wordExpansion l).τ := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  intro f
  rw [← hτ f]
  exact hm f

theorem coeff_mem_coeffSet {σ : Type} {τ : K → MvPowerSeries σ K} {I : Set K} {f : K} (hf : f ∈ I) (d : σ →₀ ℕ) :
    coeff d (τ f) ∈ coeffSet τ I :=
  ⟨f, hf, d, rfl⟩

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} {X Y : Set K} (hRS : R ≤ S) (h : X ⊆ spanIn S Y) :
    spanIn R X ⊆ spanIn S Y := by
  intro x hx
  have hx' : x ∈ Submodule.span R X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
      have e : a • y = (⟨a, hRS a.2⟩ : S) • y := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hy

theorem preserves_wordExpansion (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V)
    (hv : IsNormalSeparatedVariety V) (hinv : F.G.IsCoveredByGradedCharts V) {R : Subalgebra k K} (hR : R ∈ V) {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt R l) : Preserves (wordExpansion l).τ R :=
  hA.word_keeps l R.zero_mem (fun p hp => (hC.mapsCoeffsInto_of_isMember c hv hinv hR ((hC.word_ok c hR hl).1 p hp)).1)

theorem stableHull_eq_coeffSpan (hC : ChainProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) (J : IdealSheaf k K)
    (hv : IsNormalSeparatedVariety V) (hinv : F.G.IsCoveredByGradedCharts V) {R : Subalgebra k K} (hR : R ∈ V) {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt R l) : stableHull c J R = coeffSpan R (wordExpansion l).τ (J R) := by
  have hk : ∀ {l'}, c.IsPresentationWordAt R l' → ∀ p ∈ l', Preserves p.τ R := fun hl' p hp =>
    (hC.mapsCoeffsInto_of_isMember c hv hinv hR ((hC.word_ok c hR hl').1 p hp)).1
  ext f
  constructor
  · rintro ⟨l', hl', hf⟩
    rwa [hC.wordAt_eq c hv hR le_rfl (hk hl') (hk hl) hl' hl (J R)] at hf
  · intro hf
    exact ⟨l, hl, hf⟩

theorem preserves_stableHull (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V)
    (J : IdealSheaf k K) (hv : IsNormalSeparatedVariety V) (hinv : F.G.IsCoveredByGradedCharts V) {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K}
    (hp : IsMember c R p) : Preserves p.τ (stableHull c J R) := by
  obtain ⟨l, hl, hpl⟩ := hC.word_with c hv hR hp
  rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
  intro f hf d
  have hok := hC.word_ok c hR hl
  have hD := (hA.coeffSpan_expansionOfList (R := R) (I := J R) l (fun q hq => hC.mapsCoeffsInto_of_isMember c hv hinv hR (hok.1 q hq)) hok.2.1 p hpl).1
  exact hD (subset_spanIn (coeff_mem_coeffSet hf d))

theorem exists_isOpenIn_forall_presentationsAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V : BirationalSpace k K} (hv : IsNormalSeparatedVariety V)
    {R : Subalgebra k K} (hR : R ∈ V) {A₀ : Subalgebra k K} (hA₀ : GlobalPresentations.IsAffineChart A₀) (hRA : R ∈ spec A₀) :
    ∀ (M : List (PresentationFamily V)) (l' : List (LocalPresentation k K)), List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) M l' →
    ∃ U : BirationalSpace k K, IsOpenIn U (spec A₀) ∧ R ∈ U ∧
      ∀ R' ∈ U, List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R') M l' := by
  intro M l' h
  induction h with
  | nil => exact ⟨spec A₀, ⟨subset_rfl, fun R' h => ⟨A₀, hA₀, h, subset_rfl⟩⟩, hRA, fun _ _ => List.Forall₂.nil⟩
  | @cons m p M l' hmp _ ih =>
      obtain ⟨U, hU, hRU, hall⟩ := ih
      obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hmp
      have hR₀V : R₀ ∈ V := ((m.chart i).2.1) hR₀
      have hloc := isLocalSubalgebra_of_mem hB hV hv hR
      have hRR₀ : R = R₀ := hV.dom_eq hv hR hR₀V hloc ⟨le_rfl, subset_rfl⟩ hdom
      subst hRR₀
      have hopen : IsOpenIn (spec (m.A i)) (spec (m.A i)) :=
        ⟨subset_rfl, fun R' h => ⟨m.A i, (m.chart i).1, h, subset_rfl⟩⟩
      refine ⟨U ∩ spec (m.A i), hV.inter hU hopen, ⟨hRU, hR₀⟩, fun R' hR' => ?_⟩
      exact List.Forall₂.cons ⟨i, rfl, R', hR'.2, ⟨le_rfl, subset_rfl⟩⟩ (hall R' hR'.1)

theorem isCoherentIdeal_stableHull (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) {j} {F : TorusVarietyWithBoundary k K j}
    {V : BirationalSpace k K} (c : PresentationChain F V) {J : IdealSheaf k K} (hv : IsNormalSeparatedVariety V) (hinv : F.G.IsCoveredByGradedCharts V) (hJ : IsCoherentIdeal V J) :
    IsCoherentIdeal V (stableHull c J) := by
  apply hI.loc
  intro R hR
  obtain ⟨l, hl⟩ := hC.word_ex c hv hR
  obtain ⟨l', rfl, hfa⟩ := hl
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hV.pt hv hR
  obtain ⟨S₀, -, hS₀A, ⟨f₀, hf₀, hf₀0⟩, hJS₀⟩ := hJ A₀ hA₀ hA₀V
  obtain ⟨U, hU, hRU, hall⟩ := exists_isOpenIn_forall_presentationsAt hB hV hv hR hA₀ hRA₀ c.M l' hfa
  obtain ⟨A', hA', hRA', hA'U⟩ := hU.2 R hRU
  have hwd : ∀ R' ∈ spec A', c.IsPresentationWordAt R' (c.tor :: l') := fun R' h => ⟨l', rfl, hall R' (hA'U h)⟩
  have hV' : ∀ R' ∈ spec A', R' ∈ V := fun R' h => hA₀V (hU.1 (hA'U h))
  have hA₀' : ∀ R' ∈ spec A', R' ∈ spec A₀ := fun R' h => hU.1 (hA'U h)
  set W := wordExpansion (c.tor :: l') with hWdef
  obtain ⟨τ, hτ, -⟩ := hA.word_hom (c.tor :: l')
  have hfun : W.τ = ⇑τ := funext fun f => (hτ f).symm
  have hkeep : ∀ R' ∈ spec A', Preserves W.τ R' := fun R' h =>
    preserves_wordExpansion hA hC c hv hinv (hV' R' h) (hwd R' h)
  have hcoA : coeffSet W.τ S₀ ⊆ A' := by
    rintro g ⟨s, hs, d, rfl⟩
    refine (hB.mem_local).2 fun R' h => ?_
    exact hkeep R' h s (le_of_mem_spec hB (hA₀' R' h) (hS₀A hs)) d
  obtain ⟨T, hTsub, hTfin, hTspan⟩ := hB.fin_span (hB.chart hA').1 hcoA
  have hTA : T ⊆ A' := hTsub.trans hcoA
  refine ⟨A', T, hA', hRA', ⟨hTA, fun R' h => ?_⟩, ?_⟩
  · have hle : A' ≤ R' := le_of_mem_spec hB h
    rw [stableHull_eq_coeffSpan hC c J hv hinv (hV' R' h) (hwd R' h), hJS₀ R' (hA₀' R' h), hfun]
    rw [(hA.coeffSpan_spanIn τ (hfun ▸ hkeep R' h) (le_refl R')).1, ← hfun]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_le le_rfl
      intro x hx
      have hx' : x ∈ spanIn A' T := by rw [hTspan]; exact subset_spanIn hx
      exact spanIn_subset_spanIn_of_le hle subset_spanIn hx'
    · apply spanIn_subset_spanIn_of_le le_rfl
      intro x hx
      exact spanIn_subset_spanIn_of_le hle subset_spanIn (hTspan ▸ subset_spanIn hx)
  · by_contra hcon
    push_neg at hcon
    have h0 : coeff 0 (W.τ f₀) ∈ spanIn A' T := by rw [hTspan]; exact subset_spanIn (coeff_mem_coeffSet hf₀ 0)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, isConstantCoeffSection_wordExpansion hA] at h0
    have hbot : Submodule.span A' T = ⊥ := Submodule.span_eq_bot.2 hcon
    have h0' : f₀ ∈ Submodule.span A' T := h0
    rw [hbot, Submodule.mem_bot] at h0'
    exact hf₀0 h0'
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_isStrictlyStable_hull (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsCoherentIdeal V J → ∃ Jst, IsStrictlyStable c V Jst ∧
    (∀ R ∈ V, J R ⊆ Jst R ∧ ∀ l, c.IsPresentationWordAt R l → Jst R = coeffSpan R (wordExpansion l).τ (J R)) ∧
    ∀ R ∈ V, ∀ S (I : Set K), IsLocalSubalgebra S → Dominates S R → (∀ p, IsMember c S p → Preserves p.τ (spanIn S I)) →
      J R ⊆ spanIn S I → Jst R ⊆ spanIn S I := by
  intro K _ _ j F V c J hv hinv hJ
  refine ⟨stableHull c J, ⟨isCoherentIdeal_stableHull hB hV hI hA hC c hv hinv hJ, fun R hR p hp => preserves_stableHull hA hC c J hv hinv hR hp⟩,
    fun R hR => ⟨?_, fun l hl => stableHull_eq_coeffSpan hC c J hv hinv hR hl⟩, ?_⟩
  · obtain ⟨l, hl⟩ := hC.word_ex c hv hR
    rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
    exact hA.subset_coeffSpan (isConstantCoeffSection_wordExpansion hA l)
  · intro R hR S I hS hdom hkS hJI
    obtain ⟨l, hl⟩ := hC.word_ex c hv hR
    rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
    have hWk : Preserves (wordExpansion l).τ (spanIn S I) :=
      hA.word_keeps l (Submodule.zero_mem _) (fun p hp =>
        hkS p (isMember_of_le hB c hS hdom.1 ((hC.word_ok c hR hl).1 p hp)))
    apply spanIn_subset_spanIn_of_le hdom.1
    rintro g ⟨f, hf, d, rfl⟩
    exact hWk f (hJI hf) d

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StableHull

end StableHull

end StableHull

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem stabilityProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k)
    (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hM : ModelProperties k) (hCG : ClosureExtensionOfIdeal k) : StabilityProperties k :=
  ⟨StrictStability.isStrictlyStable_iff_isStable_and_strictlyStabilizesIdeal k hT hIc,
    StrictStability.isStrictlyStable_integralClosureIdeal_and_radicalIdeal k hT hB hV hK hI hIc,
    StrictStability.isStable_and_isStrictlyStable_add_mul_pow k hK hI hIc,
    StrictStability.isStable_and_isStrictlyStable_pullback k hB hV hK hI hIc,
    StrictStability.isStrictlyStable_extendFromOpen k hB hV hC hCG,
    StrictStability.isMember_of_le k hB,
    StableHull.exists_isStrictlyStable_hull k hB hV hI hA hC,
    StableHull.isInvariantPoint_iff_isStrictlyStable_closureIdeal k hB hV hI hC,
    StableHull.isInvariantPoint_of_radicalIn_eq_nonUnitsIn k hB hV hI hIc hT hK hC,
    StableHull.isStrictlyStable_complementIdeal k hB hV hI hT hK hC,
    StableHull.one_mem_of_isGenericTranslate k hB hV hI hIc hT,
    StableHull.isPrincipalAt_of_isGenericTranslate k hV hI hK hC,
    StrictStability.isStrictlyStable_of_isMonomialIdeal k hV hK hM hC⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
