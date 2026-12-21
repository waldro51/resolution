import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogeneousPrincipalChart

section MonomialCubeNormalSeparated

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {ι : Type} [Fintype ι] {v : ι → K'} {N : ι → ℕ} {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem isAffineChart_and_spec_cubeChartOfGenerator (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g) :
    GlobalPresentations.IsAffineChart (cubeChartOfGenerator i A₀ g v N) ∧
    spec (cubeChartOfGenerator i A₀ g v N) = {R' | R' ∈ monomialCube i F.X F.π v N ∧ ∃ R ∈ spec A₀, Dominates R' (R.map i)} ∧
    ∀ {j' : ℕ} (G' : TorusGrading k K' j'), (∀ f, IsHomogeneous F.G f → IsHomogeneous G' (i f)) → (∀ a, IsHomogeneous G' (v a)) →
      G'.IsGradedSubalgebra (cubeChartOfGenerator i A₀ g v N) := by
  obtain ⟨hc, hs, hinv⟩ :=
    hCh i ι v N F.X F.π A₀ g hQ F.var F.idl hg.chart hg.sub hg.mem hg.ne hg.gen
  refine ⟨hc, hs, ?_⟩
  intro j' G' hi hv
  exact hinv F.G G' hg.inv hg.hom hi hv

theorem spec_cubeChartOfGenerator_subset (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g) :
    spec (cubeChartOfGenerator i A₀ g v N) ⊆ monomialCube i F.X F.π v N := by
  rw [(isAffineChart_and_spec_cubeChartOfGenerator hCh hQ hg).2.1]
  intro _ h
  exact h.1

theorem mem_spec_cubeChartOfGenerator (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g)
    {R' : Subalgebra k K'} (hR' : R' ∈ monomialCube i F.X F.π v N) {R : Subalgebra k K} (hR : R ∈ spec A₀)
    (hd : Dominates R' (R.map i)) : R' ∈ spec (cubeChartOfGenerator i A₀ g v N) := by
  rw [(isAffineChart_and_spec_cubeChartOfGenerator hCh hQ hg).2.1]
  exact ⟨hR', R, hR, hd⟩

theorem exists_mem_spec_cubeChartOfGenerator (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) {s : Set (Subalgebra k K × K)}
    (hs : ∀ p ∈ s, HomogeneousPrincipalChart F p.1 p.2) (hcov : ∀ R ∈ F.X, ∃ p ∈ s, R ∈ spec p.1) {R' : Subalgebra k K'}
    (hR' : R' ∈ monomialCube i F.X F.π v N) : ∃ p ∈ s, R' ∈ spec (cubeChartOfGenerator i p.1 p.2 v N) := by
  obtain ⟨R, hR, hd, -⟩ := id hR'
  obtain ⟨p, hp, hRp⟩ := hcov R hR
  exact ⟨p, hp, mem_spec_cubeChartOfGenerator hCh hQ (hs p hp) hR' hRp hd⟩

theorem isNormalSeparatedVariety_monomialCube (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) (hCh : CubeChartsOverChart k)
    (hQ : IsCubeVariables i v N) (hP : BoundaryIdealPrincipal F) : IsNormalSeparatedVariety (monomialCube i F.X F.π v N) := by
  obtain ⟨s, hsf, hsne, hgp, hcov⟩ := exists_finite_homogeneousPrincipalChart_cover hB hI hG hV F hP
  refine ⟨⟨(fun p => cubeChartOfGenerator i p.1 p.2 v N) '' s, hsf.image _, hsne.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).1
  · ext R'
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · intro hR'
      obtain ⟨p, hp, h⟩ := exists_mem_spec_cubeChartOfGenerator hCh hQ hgp hcov hR'
      exact ⟨_, ⟨p, hp, rfl⟩, h⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
      exact spec_cubeChartOfGenerator_subset hCh hQ (hgp p hp) h
  · intro R₁ h₁ R₂ h₂ O hO hd₁ hd₂
    obtain ⟨S₁, hS₁, hdd₁, -⟩ := id h₁
    obtain ⟨S₂, hS₂, hdd₂, -⟩ := id h₂
    have e : S₁ = S₂ := F.var.2 S₁ hS₁ S₂ hS₂ (O.comap i) (mem_comap_or_inv_mem_comap i hO)
      (dominates_comap_of_dominates_of_dominates_map i hd₁ hdd₁) (dominates_comap_of_dominates_of_dominates_map i hd₂ hdd₂)
    subst e
    obtain ⟨p, hp, hRp⟩ := hcov S₁ hS₁
    have m1 := mem_spec_cubeChartOfGenerator hCh hQ (hgp p hp) h₁ hRp hdd₁
    have m2 := mem_spec_cubeChartOfGenerator hCh hQ (hgp p hp) h₂ hRp hdd₂
    have hloc : IsLocalSubalgebra O := (hB.val hO).1
    obtain ⟨R, -, huniq⟩ := hB.centre hloc ((le_of_mem_spec hB m1).trans hd₁.1)
    exact (huniq R₁ ⟨m1, hd₁⟩).trans (huniq R₂ ⟨m2, hd₂⟩).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts

end MonomialCubeNormalSeparated

section PullbackIdealGeneration

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {ι : Type} [Fintype ι] {v : ι → K'} {N : ι → ℕ} {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem exists_unique_dominated_pullbackIdeal_eq (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hQ : IsCubeVariables i v N) (hP : BoundaryIdealPrincipal F) {R' : Subalgebra k K'}
    (hR' : R' ∈ monomialCube i F.X F.π v N) :
    ∃ R ∈ F.X, Dominates R' (R.map i) ∧ (∀ R₁ ∈ F.X, Dominates R' (R₁.map i) → R₁ = R) ∧
      ∀ J : IdealSheaf k K, pullbackIdeal i F.X J R' = spanIn R' (i '' J R) := by
  obtain ⟨R, hR, hd, -, hu, -, -, hpull, -⟩ := hCen i ι v N F.X F.π hQ F.var F.idl hP R' hR'
  exact ⟨R, hR, hd, hu, hpull⟩

theorem isGeneratedOn_pullbackIdeal (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hCh : CubeChartsOverChart k) (hQ : IsCubeVariables i v N) (hP : BoundaryIdealPrincipal F)
    {A₀ : Subalgebra k K} {g : K} (hg : HomogeneousPrincipalChart F A₀ g) {J : IdealSheaf k K} {S : Set K} (hJ : IsGeneratedOn A₀ J S) :
    IsGeneratedOn (cubeChartOfGenerator i A₀ g v N) (pullbackIdeal i F.X J) (i '' S) := by
  refine ⟨?_, fun R'' hR'' => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact le_normalization _
      (Algebra.subset_adjoin (Or.inl (Or.inl ((Subalgebra.mem_map).2 ⟨s, hJ.1 hs, rfl⟩))))
  · have hmc := spec_cubeChartOfGenerator_subset hCh hQ hg hR''
    rw [(isAffineChart_and_spec_cubeChartOfGenerator hCh hQ hg).2.1] at hR''
    obtain ⟨-, R, hRA, hd⟩ := hR''
    obtain ⟨R1, hR1, hd1, hu, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hmc
    have e : R = R1 := hu R (hg.sub hRA) hd
    subst e
    rw [hpull, hJ.2 R hRA, spanIn_image_spanIn i hd.1]

theorem idealSheaf_apply_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hπ : IsCoherentIdeal X π) {R : Subalgebra k K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR (hSA hs)) (zero_mem _)
    (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem r.2 h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts

end PullbackIdealGeneration

section CubeFrame

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePullbackIdeals_of_cubeChartsOverChart (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hCh : CubeChartsOverChart k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) :
    CubePullbackIdeals k := by
  intro K K' _ _ _ _ i ι _ v N j F hQ hP
  obtain ⟨s, -, -, hgp, hcov⟩ := exists_finite_homogeneousPrincipalChart_cover hB hI hG hV F hP
  refine ⟨isNormalSeparatedVariety_monomialCube hB hI hG hV hCh hQ hP, fun J hJ => ⟨?_, ?_, fun G' hi hv => ⟨?_, fun hJi => ?_⟩⟩⟩
  · apply hI.loc
    intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator hCh hQ hgp hcov hR'
    obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hS⟩ := hJ p.1 (hgp p hp).chart (hgp p hp).sub
    exact ⟨_, i '' S, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).1, hRp, isGeneratedOn_pullbackIdeal hCen hCh hQ hP (hgp p hp) ⟨hSA, hS⟩,
      ⟨i f, ⟨f, hfS, rfl⟩, by simpa using hf0⟩⟩
  · intro π₀ hcos R' hR'
    obtain ⟨R, hR, hd, -, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hR'
    rw [hpull, hpull]
    exact spanIn_subset_radicalIn (by rintro _ ⟨f, hf, rfl⟩; exact apply_mem_radicalIn_spanIn_image i hd.1 (hcos R hR hf))
  · intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator hCh hQ hgp hcov hR'
    exact ⟨_, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).1, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).2.2 G' hi hv, hRp,
      spec_cubeChartOfGenerator_subset hCh hQ (hgp p hp)⟩
  · apply hI.inv_loc
    intro R' hR'
    obtain ⟨p, hp, hRp⟩ := exists_mem_spec_cubeChartOfGenerator hCh hQ hgp hcov hR'
    obtain ⟨S, hSA, hSh, hS⟩ := hJi p.1 (hgp p hp).chart (hgp p hp).inv (hgp p hp).sub
    exact ⟨_, i '' S, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).1, (isAffineChart_and_spec_cubeChartOfGenerator hCh hQ (hgp p hp)).2.2 G' hi hv, hRp,
      isGeneratedOn_pullbackIdeal hCen hCh hQ hP (hgp p hp) ⟨hSA, hS⟩, by rintro _ ⟨f, hf, rfl⟩; exact hi f (hSh f hf)⟩

theorem cubeFrameExists_of_cubeChartsOverChart (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hCh : CubeChartsOverChart k) (hGood : CubePointGoodOfGood k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k)
    (hI : IdealSheafProperties k) (hG : GradedSubalgebraProperties k) : CubeFrameExists k := by
  intro K K' _ _ _ _ i ι _ v N j F hQ hP j' G' hi hv
  obtain ⟨hvar, hJ⟩ := cubePullbackIdeals_of_cubeChartsOverChart k hCen hCh hB hV hI hG i ι v N F hQ hP
  obtain ⟨hidl, -, hinv⟩ := hJ F.π F.idl
  obtain ⟨hsp, hπinv⟩ := hinv G' hi hv
  refine ⟨TorusVarietyWithBoundary.mk (monomialCube i F.X F.π v N) G' (pullbackIdeal i F.X F.π) hvar hsp hidl (hπinv F.πinv) ?_, rfl, rfl, rfl, ?_⟩
  · intro R' hR' h1
    obtain ⟨R, hR, hd, hsp', -, -, -, hpullf, hqg, hone⟩ := hCen i ι v N F.X F.π hQ F.var F.idl hP R' hR'
    obtain ⟨h1R, -⟩ := hone h1
    obtain ⟨g, hg⟩ := hP R hR
    have hgood := F.reg R hR h1R
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [hg] at h1R
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span R {(0 : K)} from h1R)
      simp at ha
    have hgR : g ∈ R := idealSheaf_apply_subset hB hV F.var F.idl hR (by rw [hg]; exact Submodule.subset_span rfl)
    obtain ⟨hqe, -⟩ := hqg g hg
    have hR'q : R' ∈ spec (cubeChartOfGenerator i R g v N) := hqe ▸ hsp'
    have hπ' : pullbackIdeal i F.X F.π R' = spanIn R' {i g} := by rw [hpullf, hg, spanIn_image_spanIn_singleton i hd.1]
    have hpt : IsPoint R := by
      obtain ⟨A, hA, hRA, -⟩ := hV.pt F.var hR
      exact ⟨A, hA, hRA⟩
    exact hGood i ι v N R F.π g (pullbackIdeal i F.X F.π) hQ hpt hgR hg0 hg hgood R' hR'q hd hπ'
  · intro R' hR'
    obtain ⟨R, hR, hd, -, hpull⟩ := exists_unique_dominated_pullbackIdeal_eq hCen hQ hP hR'
    obtain ⟨g, hg⟩ := hP R hR
    exact ⟨i g, by show pullbackIdeal i F.X F.π R' = _; rw [hpull, hg, spanIn_image_spanIn_singleton i hd.1]⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeFrame
