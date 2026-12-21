module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions

@[expose] public section

section RadicalInSpanIn

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackStable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, r a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons (a := a) h t, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, by simp, h⟩
    · obtain ⟨a', ha', hr⟩ := exists_mem_of_forall₂_of_mem_right t b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span h

theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ spanIn R S :=
  (Submodule.span R S).zero_mem

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m x : K} : x ∈ spanIn R {m} ↔ ∃ a ∈ R, x = a * m := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem mul_mem_radicalIn {R : Subalgebra k K} {m x r : K} (hx : x ∈ radicalIn R {m}) (hr : r ∈ R) : r * x ∈ radicalIn R {m} := by
  obtain ⟨hxR, n, hn⟩ := hx
  refine ⟨R.mul_mem hr hxR, n, ?_⟩
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton_iff.1 hn
  exact mem_spanIn_singleton_iff.2 ⟨r ^ n * a, R.mul_mem (R.pow_mem hr n) ha, by rw [mul_pow, e]; ring⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {m z : K} (hm : m ∈ R) (hz : z ∈ R) :
    z ∈ radicalIn R {m} ↔ (⟨z, hz⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨-, n, hn⟩
    obtain ⟨a, ha, e⟩ := mem_spanIn_singleton_iff.1 hn
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, ?_⟩⟩
    apply Subtype.ext
    simp [e]
  · rintro ⟨n, hn⟩
    obtain ⟨a, e⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨hz, n, mem_spanIn_singleton_iff.2 ⟨a, a.2, ?_⟩⟩
    have := congrArg Subtype.val e
    simpa using this.symm

theorem add_mem_radicalIn {R : Subalgebra k K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radicalIn R {m}) (hy : y ∈ radicalIn R {m}) :
    x + y ∈ radicalIn R {m} := by
  have hx' := (mem_radicalIn_singleton_iff hm hx.1).1 hx
  have hy' := (mem_radicalIn_singleton_iff hm hy.1).1 hy
  rw [mem_radicalIn_singleton_iff hm (R.add_mem hx.1 hy.1)]
  exact add_mem hx' hy'

theorem zero_mem_radicalIn {R : Subalgebra k K} {m : K} : (0 : K) ∈ radicalIn R {m} :=
  ⟨R.zero_mem, 1, by rw [pow_one]; exact zero_mem_spanIn⟩

theorem spanIn_subset_radicalIn_of_forall_mem {R : Subalgebra k K} {m : K} {S : Set K} (hm : m ∈ R) (hS : ∀ y ∈ S, y ∈ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  unfold spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact zero_mem_radicalIn
  | add y z _ _ hy hz => exact add_mem_radicalIn hm hy hz
  | smul a y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact mul_mem_radicalIn hy a.2

theorem radicalIn_spanIn_singleton {R : Subalgebra k K} {m : K} : radicalIn R (spanIn R {m}) = radicalIn R {m} := by
  unfold radicalIn
  have : spanIn R (spanIn R {m}) = spanIn R {m} := by
    unfold spanIn
    rw [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]
  rw [this]
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_spanIn_image_of_mem_spanIn_comap (i : K →ₐ[k] K') {O : Subalgebra k K'} {I : Set K} {x : K} (hx : x ∈ spanIn (O.comap i) I) :
    i x ∈ spanIn O (i '' I) := by
  unfold spanIn at *
  rw [SetLike.mem_coe] at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
  | smul a y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have ha : i (a : K) ∈ O := a.2
      have h2 : (⟨i a, ha⟩ : O) • i y ∈ Submodule.span O (i '' I) := Submodule.smul_mem _ _ hy
      rwa [Subalgebra.smul_def, smul_eq_mul] at h2

theorem apply_mem_integralClosureIdeal_image (hI : IntegralClosureProperties k) (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R')
    {I : Set K} {f : K} (hf : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) : i f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (i '' I) := by
  rw [hI.val] at hf ⊢
  intro O' hO' hRO'
  have hO : IsValuationSubalgebra (O'.comap i) := fun x => by
    rcases hO' (i x) with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [Subalgebra.mem_comap, map_inv₀]; exact h)
  have hRO : R ≤ O'.comap i := fun x hx => hRO' (hR ⟨x, hx, rfl⟩)
  exact map_mem_spanIn_image_of_mem_spanIn_comap i (hf _ hO hRO)
end

section
variable {k : Type u} [Field k]

theorem isCubeVariables_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem isHomogeneous_apply_and_var_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : (∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A.F.G f → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G (i f)) ∧ ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G (v a) := by
  classical
  obtain ⟨σ, hσ⟩ := hc.wt
  refine ⟨fun f ⟨l, hl⟩ => ⟨fun b => Sum.elim l 0 (σ b), by simpa using hσ l 0 f hl⟩,
    fun a => ⟨fun b => Sum.elim 0 (Pi.single a 1) (σ b), ?_⟩⟩
  have h := hσ 0 (Pi.single a 1) 1 A.F.G.one
  have hp : (∏ b, v b ^ (Pi.single a (1 : ℤ) : ι → ℤ) b) = v a := by
    rw [Fintype.prod_eq_single a (fun b hb => by simp [Pi.single_apply, hb])]
    simp
  rwa [map_one, one_mul, hp] at h
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackStable

end RadicalInSpanIn

section StablePullbackIdealOfCube

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackStable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}

theorem preserves_expansion_of_mem_families (hF : ChainProperties k) {m' : PresentationFamily B.space} (hm' : m' ∈ B.c.M) {R' : Subalgebra k B.K} {p' : LocalPresentation k B.K}
    (hR' : R' ∈ B.space) (hp' : p' ∈ m'.presentationsAt R') : Preserves p'.τ R' :=
  (hF.mapsCoeffsInto_of_isMember B.c B.F.var B.F.inv hR' (Or.inr ⟨m', hm', hp'⟩)).1

theorem isCoherentIdeal_and_isCosupportedIn_pullbackIdeal (hQP : CubePullbackIdeals k) (hc : IsCube A B i v N) (J : IdealSheaf k A.K) (hJ : IsCoherentIdeal A.space J)
    (hJc : IsCosupportedIn A.space J A.F.π) : IsCoherentIdeal B.space (pullbackIdeal i A.space J) ∧ IsCosupportedIn B.space (pullbackIdeal i A.space J) B.F.π := by
  have hX : B.F.X = monomialCube i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨_, hP⟩ := hQP i ι v N A.F (isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, _⟩ := hP J hJ
  constructor
  · show IsCoherentIdeal B.F.X _
    rw [hX]
    exact h1
  · intro R' hR' f hf
    rw [hc.π_eq R' hR'] at hf
    exact h2 A.F.π hJc R' (hX ▸ hR') hf

theorem isStable_pullbackIdeal_of_isCube (hExistsUniqueCenterMonomialCube : ExistsUniqueCenterOfMemMonomialCube k) (hQP : CubePullbackIdeals k) (hF : ChainProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k)
    (hc : IsCube A B i v N) (J : IdealSheaf k A.K) (hJ : A.IsStable J) : B.IsStable (pullbackIdeal i A.space J) := by
  obtain ⟨⟨hJi, hJinv, hJc⟩, hJm⟩ := hJ
  have hX : B.F.X = monomialCube i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨_, hP⟩ := hQP i ι v N A.F (isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, h3⟩ := hP J hJi
  obtain ⟨hhi, hhv⟩ := isHomogeneous_apply_and_var_of_isCube hc
  have hcA : IsCosupportedIn A.space J A.F.π := fun R hR f hf =>
    hJc R hR (by rw [hId.pull_self A.F.var A.F.idl hR]; exact hf)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show IsCoherentIdeal B.F.X _
    rw [hX]
    exact h1
  · show B.F.G.IsHomogeneousIdeal B.F.X _
    rw [hX]
    exact (h3 B.F.G hhi hhv).2 hJinv
  · intro R' hR' f hf
    rw [hId.pull_self B.F.var B.F.idl hR', hc.π_eq R' hR'] at hf
    exact h2 A.F.π hcA R' (hX ▸ hR') hf
  · intro m' hm' R' hR' p' hp' f hf
    obtain ⟨m, hm, hrel⟩ := exists_mem_of_forall₂_of_mem_right hc.lifts m' hm'
    obtain ⟨p, hp, hind⟩ := (hrel R' hR').1 p' hp'
    obtain ⟨R, hR, hdom, -, -, hloc, hdomc, hpull, -, -⟩ :=
      hExistsUniqueCenterMonomialCube i ι v N A.F.X A.F.π (isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' (hX ▸ hR')
    have hpR : p ∈ m.presentationsAt R := by
      rw [← hF.at_dom m A.F.var hR hloc hdomc]
      exact hp
    have hkeep : Preserves p'.τ R' := preserves_expansion_of_mem_families hF hm' hR' hp'
    rw [hpull J] at hf ⊢
    have hsp := (hIc.span (R := R') (I := spanIn R' (i '' J R))).1
    rw [← hsp]
    refine hK.kspan p'.τ hkeep ?_ f hf
    rintro _ ⟨f0, hf0, rfl⟩ d
    obtain ⟨h, -, -, hco⟩ := hind.1
    obtain ⟨hmem, heq⟩ := hco ⟨f0, Algebra.mem_top⟩ d
    simp only [AlgHom.comp_apply, Subalgebra.coe_val] at heq
    rw [heq]
    apply mem_spanIn_of_mem
    rw [(hIc.span (R := R') (I := i '' J R)).2.1]
    exact apply_mem_integralClosureIdeal_image hIc i hdom.1 (hJm m hm R hR p hpR f0 hf0 _)

theorem mem_monomials_of_isCube (hExistsUniqueCenterMonomialCube : ExistsUniqueCenterOfMemMonomialCube k) (hc : IsCube A B i v N) (a : ι) (R' : Subalgebra k B.K) (hR' : R' ∈ B.space) :
    v a ∈ monomials B.F.π R' := by
  have hX : B.F.X = monomialCube i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨R, hR, hdom, -, -, -, -, hpull, hpr, -⟩ :=
    hExistsUniqueCenterMonomialCube i ι v N A.F.X A.F.π (isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' (hX ▸ hR')
  obtain ⟨g, hg⟩ := A.pp R hR
  obtain ⟨-, hva⟩ := hpr g hg
  obtain ⟨hvR, hv0, -, hgr⟩ := hva a
  refine ⟨hvR, hv0, ?_⟩
  rw [hc.π_eq R' hR', hpull, hg]
  apply spanIn_subset_radicalIn_of_forall_mem hvR
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hcR, rfl⟩ := mem_spanIn_singleton_iff.1 hz
  rw [map_mul]
  exact mul_mem_radicalIn hgr (hdom.1 ⟨c, hcR, rfl⟩)

theorem isStable_principalIdeal_of_isCube (hExistsUniqueCenterMonomialCube : ExistsUniqueCenterOfMemMonomialCube k) (hF : ChainProperties k) (hK : PreservationProperties k) (hB : SubalgebraSpecProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k)
    (hc : IsCube A B i v N) (a : ι) : B.IsStable (principalIdeal (v a)) := by
  have hv0 : v a ≠ 0 := hc.indep.ne_zero a
  have hvmem : ∀ R' ∈ B.space, v a ∈ R' := fun R' hR' => (mem_monomials_of_isCube hExistsUniqueCenterMonomialCube hc a R' hR').1
  have hgen : ∀ affineChart : Subalgebra k B.K, spec affineChart ⊆ B.space → v a ∈ affineChart :=
    fun affineChart hA0 => hB.mem_local.2 (fun R hR => hvmem R (hA0 hR))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro affineChart _ hA0
    exact ⟨{v a}, Set.finite_singleton _, Set.singleton_subset_iff.2 (hgen affineChart hA0), ⟨v a, rfl, hv0⟩,
      fun R _ => rfl⟩
  · intro affineChart _ _ hA0
    exact ⟨{v a}, Set.singleton_subset_iff.2 (hgen affineChart hA0), by rintro _ rfl; exact (isHomogeneous_apply_and_var_of_isCube hc).2 a,
      fun R _ => rfl⟩
  · intro R' hR' f hf
    rw [hId.pull_self B.F.var B.F.idl hR'] at hf
    have hm := (mem_monomials_of_isCube hExistsUniqueCenterMonomialCube hc a R' hR').2.2 hf
    show f ∈ radicalIn R' (spanIn R' {v a})
    rw [radicalIn_spanIn_singleton]
    exact hm
  · intro m' hm' R' hR' p' hp' f hf
    obtain ⟨m, hm, hrel⟩ := exists_mem_of_forall₂_of_mem_right hc.lifts m' hm'
    obtain ⟨p, -, hind⟩ := (hrel R' hR').1 p' hp'
    have hkeep : Preserves p'.τ R' := preserves_expansion_of_mem_families hF hm' hR' hp'
    have hsp := (hIc.span (R := R') (I := principalIdeal (v a) R')).1
    rw [← hsp]
    refine hK.kspan p'.τ hkeep ?_ f hf
    rintro _ rfl d
    classical
    rw [hind.2 a, coeff_C]
    split_ifs
    · apply mem_spanIn_of_mem
      apply (hIc.span (R := R') (I := principalIdeal (v a) R')).2.2.1
      exact mem_spanIn_of_mem (mem_spanIn_of_mem rfl)
    · exact zero_mem_spanIn
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackStable

end StablePullbackIdealOfCube

section CubePullbackStable

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePullbackStable_of_chainProperties (hUniqueCubeCenter : ExistsUniqueCenterOfMemMonomialCube k) (hQP : CubePullbackIdeals k) (hF : ChainProperties k) (hK : PreservationProperties k) (hB : SubalgebraSpecProperties k) (hId : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) : CubePullbackStable k := by
  intro A B i ι _ v N hc
  refine ⟨fun J hJ => CubePullbackStable.isStable_pullbackIdeal_of_isCube hUniqueCubeCenter hQP hF hK hId hIc hc J hJ,
    fun J hJ hJc => CubePullbackStable.isCoherentIdeal_and_isCosupportedIn_pullbackIdeal hQP hc J hJ hJc, ?_⟩
  intro a
  exact ⟨CubePullbackStable.isStable_principalIdeal_of_isCube hUniqueCubeCenter hF hK hB hId hIc hc a, fun R' hR' => CubePullbackStable.mem_monomials_of_isCube hUniqueCubeCenter hc a R' hR'⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubePullbackStable
