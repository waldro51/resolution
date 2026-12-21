module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints

@[expose] public section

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
