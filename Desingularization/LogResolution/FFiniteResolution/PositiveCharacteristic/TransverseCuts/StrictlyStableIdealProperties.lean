module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure

@[expose] public section

section IdealPreservation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma preserves_spanIn (hK : PreservationProperties k) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {S : Set K}
    (hR : Preserves τ (R : Set K)) (hS : Preserves τ S) : Preserves τ (spanIn R S) :=
  fun f hf => hK.kspan τ hR (fun g hg d => Submodule.subset_span (hS g hg d)) f hf

lemma preserves_union {τ : K → MvPowerSeries σ K} {I J : Set K} (hI : Preserves τ I) (hJ : Preserves τ J) :
    Preserves τ (I ∪ J) := by
  rintro f (hf | hf) d
  · exact Or.inl (hI f hf d)
  · exact Or.inr (hJ f hf d)

lemma preserves_iUnion {ι : Type*} {τ : K → MvPowerSeries σ K} {E : ι → Set K} (hE : ∀ i, Preserves τ (E i)) :
    Preserves τ (⋃ i, E i) := by
  intro f hf d
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf
  exact Set.mem_iUnion.2 ⟨i, hE i f hi d⟩

lemma hasCoeffsIn_spanIn_mul_of_mem (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {I J : Set K}
    (hI : Preserves τ I) (hJ : Preserves τ J) (f : K) (hf : f ∈ {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) :
    HasCoeffsIn (spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) (τ f) := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  intro d
  rw [map_mul, coeff_mul]
  exact Submodule.sum_mem _ fun e _ => Submodule.subset_span ⟨_, hI a ha e.1, _, hJ b hb e.2, rfl⟩

lemma preserves_spanIn_mul (hK : PreservationProperties k) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {I J : Set K}
    (hR : Preserves τ (R : Set K)) (hI : Preserves τ I) (hJ : Preserves τ J) :
    Preserves τ (spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b}) :=
  fun f hf => hK.kspan τ hR (hasCoeffsIn_spanIn_mul_of_mem τ hI hJ) f hf

lemma span_pow_succ_eq_spanIn_mul {R : Subalgebra k K} (I : Set K) (n : ℕ) :
    (((Submodule.span R I) ^ (n + 1) : Submodule R K) : Set K) =
      spanIn R {f | ∃ a ∈ (((Submodule.span R I) ^ n : Submodule R K) : Set K), ∃ b ∈ I, f = a * b} := by
  rw [pow_succ]
  unfold spanIn
  conv_lhs => rw [← Submodule.span_eq ((Submodule.span R I) ^ n), Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_mul, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma preserves_one (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : Preserves τ (R : Set K)) :
    Preserves τ (((1 : Submodule R K)) : Set K) := by
  intro f hf d
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hf
  exact Submodule.mem_one.2 ⟨⟨_, hR _ y.2 d⟩, rfl⟩

lemma preserves_span_pow (hK : PreservationProperties k) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {R : Subalgebra k K} {I : Set K}
    (hR : Preserves τ (R : Set K)) (hI : Preserves τ I) (n : ℕ) :
    Preserves τ (((Submodule.span R I) ^ n : Submodule R K) : Set K) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact preserves_one τ hR
  | succ n ih =>
    rw [span_pow_succ_eq_spanIn_mul]
    exact preserves_spanIn_mul hK τ hR ih hI

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties

end IdealPreservation

section StableIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

lemma isPoint_of_mem (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA, hRA⟩

lemma isOpenIn_self (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

lemma exists_eq_presentation_of_mem_presentationsAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (m : PresentationFamily X) {R : Subalgebra k K}
    (hR : R ∈ X) {p : LocalPresentation k K} (hp : p ∈ m.presentationsAt R) : ∃ i, p = m.p i ∧ R ∈ spec (m.A i) := by
  obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hp
  have h0 : R₀ ∈ X := (m.chart i).2.1 hR₀
  have e : R = R₀ := hV.dom_eq hX hR h0 (isLocalSubalgebra_of_mem hB hV hX hR) ⟨le_rfl, subset_rfl⟩ hdom
  exact ⟨i, rfl, e ▸ hR₀⟩

lemma preserves_of_mem_presentationsAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (m : PresentationFamily X)
    {R : Subalgebra k K} (hR : R ∈ X) {p : LocalPresentation k K} (hp : p ∈ m.presentationsAt R) : Preserves p.τ (R : Set K) := by
  obtain ⟨i, rfl, hRs⟩ := exists_eq_presentation_of_mem_presentationsAt hB hV hX m hR hp
  exact hK.kloc (m.p i).τ (m.p i).id0 (hK.kalg (m.chart i).2.2.1).1 (hB.spec_iff.1 hRs).2

lemma mem_presentationsAt_of_le (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (m : PresentationFamily X)
    {R ξ : Subalgebra k K} (hR : R ∈ X) (hξ : ξ ∈ X) (hle : R ≤ ξ) {p : LocalPresentation k K} (hp : p ∈ m.presentationsAt R) :
    p ∈ m.presentationsAt ξ := by
  obtain ⟨i, rfl, hRs⟩ := exists_eq_presentation_of_mem_presentationsAt hB hV hX m hR hp
  have h1 : ξ ∈ spec R := (hV.gen hX hR).2 ⟨hξ, hle⟩
  exact ⟨i, rfl, ξ, hB.trans hRs h1, le_rfl, subset_rfl⟩

lemma mem_integralClosureIdeal_of_mem (hIc : IntegralClosureProperties k) {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S :=
  hIc.span.2.2.1 (Submodule.subset_span h)

lemma mem_radicalIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hR : x ∈ R) (h : x ∈ S) : x ∈ radicalIn R S :=
  ⟨hR, 1, by rw [pow_one]; exact Submodule.subset_span h⟩
end

variable {k : Type u} [Field k]

lemma preserves_subalgebra_of_mem_space (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (A : LocalizedFrame k) :
    ∀ R ∈ A.space, ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt R) → Preserves p.τ (R : Set A.K) := by
  rintro R hR p (rfl | ⟨m, -, hp⟩)
  · exact hT.keeps_sp A.c.isTor A.F.inv R hR
  · exact preserves_of_mem_presentationsAt hB hV hK A.F.var m hR hp

lemma isHomogeneousIdeal_of_isStrictlyStable (hT : TorusPresentationProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) (h : IsStrictlyStable A.c J) :
    A.F.G.IsHomogeneousIdeal A.space J :=
  (hT.invIdl_iff A.c.isTor A.F.inv hJ).2 fun R hR => h R hR _ (Or.inl rfl)

lemma torus_preserves_of_isStable (hT : TorusPresentationProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : A.IsStable J) :
    ∀ R ∈ A.space, Preserves A.c.tor.τ (J R) :=
  (hT.invIdl_iff A.c.isTor A.F.inv hJ.1.1).1 hJ.1.2.1

lemma isStable_of_isStrictlyStable (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hT : TorusPresentationProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J)
    (hc : IsCosupportedIn A.space J A.F.π) (hs : IsStrictlyStable A.c J) : A.IsStable J := by
  refine ⟨⟨hJ, isHomogeneousIdeal_of_isStrictlyStable hT A hJ hs, fun R hR => ?_⟩, fun m hm R hR p hp f hf d => ?_⟩
  · rw [hI.pull_self A.F.var A.F.idl hR]; exact hc R hR
  · exact mem_integralClosureIdeal_of_mem hIc (hs R hR p (Or.inr ⟨m, hm, hp⟩) f hf d)

lemma isStrictlyStable_of_isStable (hT : TorusPresentationProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (h : A.IsStable J)
    (hcl : ∀ R ∈ A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) ⊆ J R) : IsStrictlyStable A.c J := by
  rintro R hR p (rfl | ⟨m, hm, hp⟩)
  · exact torus_preserves_of_isStable hT A h R hR
  · exact fun f hf d => hcl R hR (h.2 m hm R hR p hp f hf d)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties

end StableIdeal

section StableIdealOperations

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

lemma one_mem_spanIn_of_inv_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} {f : K}
    (hf : f ∈ S) (h0 : f ≠ 0) (hinv : f⁻¹ ∈ R) : (1 : K) ∈ spanIn R S := by
  have h : (⟨f⁻¹, hinv⟩ : R) • f ∈ Submodule.span R S :=
    Submodule.smul_mem _ _ (Submodule.subset_span hf)
  have e : (⟨f⁻¹, hinv⟩ : R) • f = 1 := by
    show f⁻¹ * f = 1
    exact inv_mul_cancel₀ h0
  rw [e] at h
  exact h

variable {k : Type u} [Field k]

lemma integralClosureIdeal_eq_of_isPrincipalAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hIc : IntegralClosureProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (hp : IsPrincipalAt J R) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) = J R := by
  obtain ⟨g, hg⟩ := hp
  rw [hg, hIc.span.2.1, hIc.princ (hB.pt (isPoint_of_mem hV A.F.var hR)).2.1]

lemma isStrictlyStable_boundaryIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hT : TorusPresentationProperties k) (A : LocalizedFrame k) : IsStrictlyStable A.c A.F.π := by
  rintro R hR p (rfl | ⟨m, hm, hp⟩)
  · exact (hT.invIdl_iff A.c.isTor A.F.inv A.F.idl).1 A.F.πinv R hR
  · intro f hf d
    have e := hI.pull_self A.F.var A.F.idl hR
    have h := A.c.πst m hm R hR p hp f (by rw [e]; exact hf) d
    rw [e, integralClosureIdeal_eq_of_isPrincipalAt hB hV hIc A hR (A.pp R hR)] at h
    exact h

lemma isStrictlyStable_integralClosureIdeal_radicalIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hM : ModelProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k)
    (hStableIdealClosureProperties : StableIdealClosureProperties k) (A : LocalizedFrame k) (J : IdealSheaf k A.K) (h : A.IsStable J) :
    A.IsStable (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) ∧ IsStrictlyStable A.c (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) ∧ IsStrictlyStable A.c (radicalIdeal J) := by
  have hst : A.IsStable (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) :=
    ((hStableIdealClosureProperties A.K A.j A.F A.F.X A.F.X A.c (hM.self A.F).1 (isOpenIn_self hV A.F.var) A.F.inv).1 J h).1
  refine ⟨hst, isStrictlyStable_of_isStable hT A hst fun R _ => (hIc.span.2.2.2).subset, ?_⟩
  intro R hR p hp
  have hJR : J R ⊆ R := (hI.at_pt (isOpenIn_self hV A.F.var) h.1.1 hR).1
  have hkR := preserves_subalgebra_of_mem_space hB hV hK hT A R hR p hp
  show Preserves p.τ (radicalIn R (J R))
  apply hK.krad p.τ hkR hJR
  intro f hf d
  rcases hp with rfl | ⟨m, hm, hp⟩
  · have h1 := torus_preserves_of_isStable hT A h R hR f hf d
    exact mem_radicalIn_of_mem (hJR h1) h1
  · exact hIc.sub (hB.pt (isPoint_of_mem hV A.F.var hR)).2.1 hJR (h.2 m hm R hR p hp f hf d)

lemma isStrictlyStable_mulIdeal_addIdeal_powIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (A : LocalizedFrame k) (I J : IdealSheaf k A.K)
    (hI' : IsStrictlyStable A.c I) (hJ' : IsStrictlyStable A.c J) :
    IsStrictlyStable A.c (mulIdeal I J) ∧ IsStrictlyStable A.c (addIdeal I J) ∧ ∀ n, IsStrictlyStable A.c (powIdeal I n) := by
  refine ⟨fun R hR p hp => ?_, fun R hR p hp => ?_, fun n R hR p hp => ?_⟩
  · exact preserves_spanIn_mul hK p.τ (preserves_subalgebra_of_mem_space hB hV hK hT A R hR p hp) (hI' R hR p hp) (hJ' R hR p hp)
  · exact preserves_spanIn hK p.τ (preserves_subalgebra_of_mem_space hB hV hK hT A R hR p hp)
      (preserves_union (hI' R hR p hp) (hJ' R hR p hp))
  · exact preserves_span_pow hK p.τ (preserves_subalgebra_of_mem_space hB hV hK hT A R hR p hp) (hI' R hR p hp) n

lemma isStrictlyStable_closureIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (hξ : ξ ∈ A.space)
    (hN : ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → Preserves p.τ (nonUnitsIn ξ)) : IsStrictlyStable A.c (closureIdeal ξ) := by
  intro R hR p hp f hf d
  refine ⟨preserves_subalgebra_of_mem_space hB hV hK hT A R hR p hp f hf.1 d, fun hle => ?_⟩
  have hp' : p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ := by
    rcases hp with h | ⟨m, hm, hp⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, mem_presentationsAt_of_le hB hV A.F.var m hR hξ hle hp⟩
  exact hN p hp' f (hf.2 hle) d

lemma one_mem_boundaryIdeal_top (hV : VarietyProperties k) (A : LocalizedFrame k) : (1 : A.K) ∈ A.F.π ⊤ := by
  obtain ⟨C, hC, hTC, hCX⟩ := hV.pt A.F.var (hV.top A.F.var)
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hgen⟩ := A.F.idl C hC hCX
  rw [hgen ⊤ hTC]
  exact one_mem_spanIn_of_inv_mem hfS hf0 trivial

lemma isStable_closureIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hT : TorusPresentationProperties k) (A : LocalizedFrame k) (ξ : Subalgebra k A.K)
    (hξ : ξ ∈ A.space) (hs : IsStrictlyStable A.c (closureIdeal ξ)) (hπ : (1 : A.K) ∉ A.F.π ξ) : A.IsStable (closureIdeal ξ) := by
  have hne : ξ ≠ ⊤ := by
    rintro rfl
    exact hπ (one_mem_boundaryIdeal_top hV A)
  refine isStable_of_isStrictlyStable hI hIc hT A (hI.closure A.F.var hξ hne).1 ?_ hs
  intro R hR f hf
  have hfR : f ∈ R := (hI.at_pt (isOpenIn_self hV A.F.var) A.F.idl hR).1 hf
  refine mem_radicalIn_of_mem hfR ⟨hfR, fun hle => ⟨hle hfR, fun hU => hπ ?_⟩⟩
  rw [hI.gen A.F.var A.F.idl hR hξ hle]
  exact one_mem_spanIn_of_inv_mem hf hU.2.1 hU.2.2

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties

end StableIdealOperations

section StrictlyStableIdealProperties

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties
universe u

theorem strictlyStableIdealProperties_of_stableIdealClosure {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) (hM : ModelProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hStableIdealClosureProperties : GlobalPresentations.StableIdealClosureProperties k) : StrictlyStableIdealProperties k := by
  intro A
  refine ⟨fun J hJ hc hs => isStable_of_isStrictlyStable hI hIc hT A hJ hc hs,
    fun J h => isStrictlyStable_integralClosureIdeal_radicalIdeal hB hV hI hIc hM hK hT hStableIdealClosureProperties A J h,
    fun J hJ => isStrictlyStable_of_isStable hT A hJ.1 fun R hR => (integralClosureIdeal_eq_of_isPrincipalAt hB hV hIc A hR (hJ.2 R hR)).subset,
    fun R hR p hp => preserves_subalgebra_of_mem_space hB hV hK hT A R hR p hp,
    fun I J hI' hJ' => isStrictlyStable_mulIdeal_addIdeal_powIdeal hB hV hK hT A I J hI' hJ',
    fun r E hE R hR p hp => preserves_spanIn hK p.τ (preserves_subalgebra_of_mem_space hB hV hK hT A R hR p hp)
      (preserves_iUnion fun i => hE i R hR p hp),
    fun ξ hξ hN => isStrictlyStable_closureIdeal hB hV hK hT A ξ hξ hN,
    fun ξ hξ J hJ hsub hrad => isStrictlyStable_closureIdeal hB hV hK hT A ξ hξ fun p hp => ?_,
    fun ξ hξ hs hπ => isStable_closureIdeal hV hI hIc hT A ξ hξ hs hπ,
    fun J hJ hs => ⟨isHomogeneousIdeal_of_isStrictlyStable hT A hJ hs, fun M => ?_⟩⟩
  · rw [← hrad]
    exact hK.krad p.τ (preserves_subalgebra_of_mem_space hB hV hK hT A ξ hξ p hp) hsub
      fun f hf d => mem_radicalIn_of_mem (hsub (hJ ξ hξ p hp f hf d)) (hJ ξ hξ p hp f hf d)
  · have hP : IsCoherentIdeal A.space (powIdeal A.F.π M) := (hI.ops A.F.idl A.F.idl).2.2.1 M
    have hπs := isStrictlyStable_boundaryIdeal hB hV hI hIc hT A
    refine isStable_of_isStrictlyStable hI hIc hT A (hI.ops hJ hP).2.1 ?_
      (isStrictlyStable_mulIdeal_addIdeal_powIdeal hB hV hK hT A J _ hs ((isStrictlyStable_mulIdeal_addIdeal_powIdeal hB hV hK hT A _ _ hπs hπs).2.2 M)).2.1
    intro R hR f hf
    have hfR : f ∈ R := (hI.at_pt (isOpenIn_self hV A.F.var) A.F.idl hR).1 hf
    exact ⟨hfR, M, Submodule.subset_span (Submodule.subset_span
      (Or.inr (Submodule.pow_mem_pow _ (Submodule.subset_span hf) M)))⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end StrictlyStableIdealProperties
