module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ProductOfClosureIdeals

@[expose] public section

section PartialPrincipalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isPoint_of_mem (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA, hRA⟩

lemma eq_spanIn_one_of_one_mem {J : IdealSheaf k K} {R : Subalgebra k K} (hsub : J R ⊆ R) (hspan : spanIn R (J R) = J R)
    (h1 : (1 : K) ∈ J R) : J R = spanIn R {1} := by
  rw [spanIn_one]
  refine Set.Subset.antisymm hsub fun x hx => ?_
  rw [← hspan]
  have h := Submodule.smul_mem (Submodule.span R (J R)) (⟨x, hx⟩ : R) (Submodule.subset_span h1)
  have e : (⟨x, hx⟩ : R) • (1 : K) = x := by show x * 1 = x; rw [mul_one]
  rw [e] at h
  exact h

lemma spanIn_pullback (W : BirationalSpace k K) (J : IdealSheaf k K) (R : Subalgebra k K) : spanIn R (pullback W J R) = pullback W J R :=
  spanIn_spanIn _

lemma one_mem_addIdeal_right {I J : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ J R) : (1 : K) ∈ addIdeal I J R :=
  subset_spanIn _ (Or.inr h)

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

structure PartialPrincipalization (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K) (I₂ : IdealSheaf k A.K)
    (F₂ : TorusVarietyWithBoundary k A.K A.j) (c₂ : PresentationChain F₂ F₂.X) (pp₂ : BoundaryIdealPrincipal F₂) : Prop where
  st : A.IsStable I₂
  X_eq : F₂.X = normalizedBlowup A.space I₂
  loc : BallAppending.IsLocalization A.F F₂ A.c c₂ I₂
  iso : IsIsoOffLocus A φ I₂
  usnc : IsSncWhereRadiusIsUnit (withFrame A F₂ c₂ pp₂)
  split : ∀ R ∈ F₂.X, pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R ∨ pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R
  sncOfPullbackProper : ∀ R ∈ F₂.X, (1 : A.K) ∉ pullback A.space (prodClosureIdeals l) R → IsSimpleNormalCrossingsAt A.boundaryIdeal R
  pullbackNotSubsetProdClosure : ∀ R ∈ F₂.X, ∀ ξ' ∈ l, R ≤ ξ' → ¬ pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R
  xi : ξ ∈ F₂.X ∧ pullback A.space φ ξ ⊆ pullback A.space (prodClosureIdeals l) ξ
  princ : ∀ R ∈ F₂.X, IsPrincipalAt (addIdeal (pullback A.space (prodClosureIdeals l)) (pullback A.space φ)) R

def DeeperStrataConditions (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (l : List (Subalgebra k A.K)) : Prop :=
  ∀ ξ' ∈ l, ξ' ∈ A.space ∧ (1 : A.K) ∈ φ ξ' ∧ A.IsStable (closureIdeal ξ') ∧
    (∀ R ∈ A.space, IsSimpleNormalCrossingsAt A.F.π R → IsMonomialIdeal A.F.π (closureIdeal ξ') R) ∧ ∀ R ∈ A.space, R ≤ ξ' → IsSimpleNormalCrossingsAt A.F.π R

lemma isSimpleNormalCrossingsAt_of_one_mem {A : LocalizedFrame k} {φ : IdealSheaf k A.K} {N : ℕ} {E : Fin N → IdealSheaf k A.K} (h : IsBoundaryComponentIdeals A φ E)
    {R : Subalgebra k A.K} (hR : R ∈ A.space) (h1 : (1 : A.K) ∈ φ R) : IsSimpleNormalCrossingsAt A.F.π R := by
  obtain ⟨C, -, hC, -⟩ := h.loc R hR h1
  exact ⟨C, hC⟩

lemma boundaryIdeal_eq_frame_boundaryIdeal (hI : IdealSheafProperties k) (A : LocalizedFrame k) {R : Subalgebra k A.K} (hR : R ∈ A.space) : A.boundaryIdeal R = A.F.π R :=
  hI.pull_self A.F.var A.F.idl hR

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_partialPrincipalization (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hSO : StableUnderIdealOps k)
    (hMonomialIdealProperties : MonomialIdealProperties k) (hLR : LogResolutionOfLogRegularLocus k) (hLE : ExistsLocalization k) (hUS : SncWhereRadiusIsUnitPreserved k) (hLK : LocalizationPreservesProperties k)
    (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (hset : IsPrincipalBoundaryComponentIdeals A φ E) (hl : DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ) (hξl : ∀ ξ' ∈ l, ¬ ξ ≤ ξ') :
    ∃ (I₂ : IdealSheaf k A.K) (F₂ : TorusVarietyWithBoundary k A.K A.j) (c₂ : PresentationChain F₂ F₂.X) (pp₂ : BoundaryIdealPrincipal F₂), PartialPrincipalization A φ l ξ I₂ F₂ c₂ pp₂ := by
  have hX := A.F.var
  have hσ : A.IsStable (prodClosureIdeals l) := isStable_prodClosureIdeals hSO A l fun ξ' h => (hl ξ' h).2.2.1
  have hφ : A.IsStable φ := hset.1.phi
  have hmm : A.IsStable (addIdeal (prodClosureIdeals l) φ) := ((hSO A.K A.j A.F A.c).2 _ _ hσ hφ).1
  have hmmI : IsCoherentIdeal A.space (addIdeal (prodClosureIdeals l) φ) := hmm.1.1
  obtain ⟨I₂, hI₂, hover, hres, hkeep, -⟩ := hLR A _ hmm
  have hv1 := hN.var hX hmmI
  have hv2 := hN.var hX hI₂.1.1
  have hW2 : IsNormalSeparatedVariety (normalizedBlowup A.space I₂) := hv2.1
  have iso : IsIsoOffLocus A φ I₂ := by
    intro R hR h1
    have hsub : addIdeal (prodClosureIdeals l) φ R ⊆ R := subset_of_isCoherentIdeal hI hV hX hmmI hR
    have hR1 : R ∈ normalizedBlowup A.space (addIdeal (prodClosureIdeals l) φ) := (hN.of_princ hX hmmI hR).2
      ⟨1, eq_spanIn_one_of_one_mem hsub (spanIn_eq_of_isCoherentIdeal hI hV hX hmmI hR) (one_mem_addIdeal_right h1)⟩
    exact hkeep R hR1 (isSimpleNormalCrossingsAt_congr (boundaryIdeal_eq_frame_boundaryIdeal hI A hR) (isSimpleNormalCrossingsAt_of_one_mem hset.1 hR h1))
  have hinv : A.F.G.IsCoveredByGradedCharts (normalizedBlowup A.space I₂) := hv2.2.2.2 A.F.G A.F.inv hI₂.1.2.1
  obtain ⟨F₂, c₂, hX₂, hloc, pp₂⟩ := hLE A I₂ (normalizedBlowup A.space I₂) hI₂ (isOpenIn_self hV hW2) ⟨ξ, iso ξ hξ hξφ⟩ hinv
  have hoverX : BirationalSubalgebras.LiesOver (normalizedBlowup A.space I₂) A.space := liesOver_trans hover hv1.2.1.1
  have hkp := hLK A I₂ F₂ c₂ pp₂ hloc
  have hσ2 : IsCoherentIdeal F₂.X (pullback A.space (prodClosureIdeals l)) := (hkp.2.1 _ hσ).1.1
  have hφ2 : IsCoherentIdeal F₂.X (pullback A.space φ) := (hkp.2.1 _ hφ).1.1
  rw [hX₂] at hσ2 hφ2
  have hprinc : ∀ R ∈ normalizedBlowup A.space I₂, IsPrincipalAt (addIdeal (pullback A.space (prodClosureIdeals l)) (pullback A.space φ)) R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hoverX R hR
    have hRl : BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hW2 hR
    obtain ⟨g, hg⟩ := ((hN2.over_iff hX hmmI (fun R' h => isPoint_of_mem hV hW2 h) hoverX).2 hover) R hR
    exact ⟨g, by rw [← (hI.pull_ops hX hRl ⟨R₀, hR₀, hd⟩).2.1]; exact hg⟩
  refine ⟨I₂, F₂, c₂, pp₂, ⟨hI₂, hX₂, hloc, iso, hUS.1 A _ I₂ F₂ c₂ pp₂ hmm hloc hover hres, ?_, ?_, ?_, ?_,
    fun R hR => hprinc R (by rw [← hX₂]; exact hR)⟩⟩
  · intro R hR
    rw [hX₂] at hR
    obtain ⟨R₀, hR₀, hd⟩ := hoverX R hR
    have hRl : BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hW2 hR
    obtain ⟨g, hg⟩ := hprinc R hR
    obtain ⟨f, hf, hf0⟩ := exists_ne_zero_mem_of_isCoherentIdeal hI hV hX hφ.1.1 hR₀
    have hfR : f ∈ pullback A.space φ R := by
      rw [hI.pull_at hX hR₀ hRl hd]; exact subset_spanIn _ hf
    have hg0 : g ≠ 0 := by
      rintro rfl
      have : f ∈ spanIn R ({0} : Set A.K) := by rw [← hg]; exact subset_spanIn _ (Or.inr hfR)
      unfold spanIn at this
      rw [Submodule.span_singleton_eq_bot.2 rfl] at this
      exact hf0 this
    obtain ⟨t, ht, -, he⟩ := hB.gen_of_princ hRl hg0 hg
    rcases ht with ht | ht
    · left
      calc pullback A.space φ R ⊆ addIdeal (pullback A.space (prodClosureIdeals l)) (pullback A.space φ) R := fun x hx => subset_spanIn _ (Or.inr hx)
        _ = spanIn R {t} := he
        _ ⊆ pullback A.space (prodClosureIdeals l) R := spanIn_subset_of_spanIn_eq (Set.singleton_subset_iff.2 ht) (spanIn_pullback _ _ _)
    · right
      calc pullback A.space (prodClosureIdeals l) R ⊆ addIdeal (pullback A.space (prodClosureIdeals l)) (pullback A.space φ) R := fun x hx => subset_spanIn _ (Or.inl hx)
        _ = spanIn R {t} := he
        _ ⊆ pullback A.space φ R := spanIn_subset_of_spanIn_eq (Set.singleton_subset_iff.2 ht) (spanIn_pullback _ _ _)
  · intro R hR h1
    rw [hX₂] at hR
    obtain ⟨R₁, hR₁, hd₁⟩ := hover R hR
    obtain ⟨R₀, hR₀, hd₀⟩ := hv1.2.1.1 R₁ hR₁
    have hRl : BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hW2 hR
    have h0 : (1 : A.K) ∉ prodClosureIdeals l R₀ := by
      intro h; apply h1
      rw [hI.pull_at hX hR₀ hRl (dominates_trans hd₁ hd₀)]; exact subset_spanIn _ h
    obtain ⟨ξ', hξ', hle⟩ := exists_le_of_one_not_mem_prodClosureIdeals l h0
    have hsnc : IsSimpleNormalCrossingsAt A.F.π R₀ := (hl ξ' hξ').2.2.2.2 R₀ hR₀ hle
    obtain ⟨-, -, c3, c4, c5, -⟩ := hMonomialIdealProperties A
    have hmono : IsMonomialIdeal A.F.π (addIdeal (prodClosureIdeals l) φ) R₀ :=
      (c4 R₀ hR₀ _ _ (isMonomialIdeal_prodClosureIdeals hSO hMonomialIdealProperties A l hR₀ fun ξ'' h => (hl ξ'' h).2.2.2.1 R₀ hR₀ hsnc)
        (c5 φ hφ.1 R₀ hR₀ (hset.2 R₀ hR₀).1)).2.1
    have hgood := (c3 _ hmm.1 R₀ hR₀ (isLogRegular_of_isSimpleNormalCrossingsAt hsnc) hmono).2 R₁ hR₁ hd₀
    exact hres R hR R₁ hR₁ hd₁ hgood
  · intro R hR ξ' hξ' hle hsub
    rw [hX₂] at hR
    obtain ⟨hξ'X, hξ'φ, -⟩ := hl ξ' hξ'
    have hξ'2 : ξ' ∈ normalizedBlowup A.space I₂ := iso ξ' hξ'X hξ'φ
    have e1 := hI.gen hW2 hφ2 hR hξ'2 hle
    have e2 := hI.gen hW2 hσ2 hR hξ'2 hle
    have h1 : (1 : A.K) ∈ pullback A.space (prodClosureIdeals l) ξ' := by
      rw [e2]; refine spanIn_mono hsub ?_
      rw [← e1, hI.pull_self hX hφ.1.1 hξ'X]; exact hξ'φ
    rw [hI.pull_self hX hσ.1.1 hξ'X] at h1
    exact one_not_mem_nonUnitsIn ξ' (prodClosureIdeals_subset_nonUnitsIn hB l hξ' (isLocalSubalgebra_of_mem hB hV hX hξ'X) h1)
  · refine ⟨by rw [hX₂]; exact iso ξ hξ hξφ, ?_⟩
    rw [hI.pull_self hX hφ.1.1 hξ, hI.pull_self hX hσ.1.1 hξ]
    have h1 := one_mem_prodClosureIdeals l (R := ξ) hξl
    intro x hx
    have hx' : x ∈ (ξ : Set A.K) := subset_of_isCoherentIdeal hI hV hX hφ.1.1 hξ hx
    rw [eq_spanIn_one_of_one_mem (prodClosureIdeals_subset l ξ) (spanIn_eq_of_isCoherentIdeal hI hV hX hσ.1.1 hξ) h1, spanIn_one]
    exact hx'

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction

end PartialPrincipalization

section PartialPrincipalizationLocalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isCoherentIdeal_of_subset {V W : BirationalSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal W J) (hVW : V ⊆ W) : IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hVW)

lemma isHomogeneousIdeal_of_subset {j : ℕ} {G : TorusGrading k K j} {V W : BirationalSpace k K} {J : IdealSheaf k K} (h : G.IsHomogeneousIdeal W J) (hVW : V ⊆ W) :
    G.IsHomogeneousIdeal V J :=
  fun A hA hAi hAV => h A hA hAi (hAV.trans hVW)

lemma subset_of_one_mem_of_spanIn_eq {R : Subalgebra k K} {S : Set K} (hS : spanIn R S = S) (h1 : (1 : K) ∈ S) : (R : Set K) ⊆ S := by
  intro x hx
  rw [← hS]
  have h := Submodule.smul_mem (Submodule.span R S) (⟨x, hx⟩ : R) (Submodule.subset_span h1)
  have e : (⟨x, hx⟩ : R) • (1 : K) = x := by
    show x * 1 = x
    rw [mul_one]
  rw [e] at h
  exact h

lemma addIdeal_eq_left {I J : IdealSheaf k K} {R : Subalgebra k K} (hJ : J R ⊆ I R) (hI : spanIn R (I R) = I R) :
    addIdeal I J R = I R := by
  unfold addIdeal
  rw [Set.union_eq_self_of_subset_right hJ, hI]

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_localization_stableIdeal_of_partialPrincipalization (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hSO : StableUnderIdealOps k) (hLE : ExistsLocalization k)
    (hLF : LocalizationProperties k) (hUS : SncWhereRadiusIsUnitPreserved k) (hLK : LocalizationPreservesProperties k) (hLS : ResolutionNearStratumClosure k)
    (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (r m s : ℕ) (hset : IsPrincipalBoundaryComponentIdeals A φ E) (hl : DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ)
    (hcod : A.HasCodimLE m) (hsm : A.ResolvedForSmaller m s) (hsr : s + 1 < r) (hne : ξ ≠ ⊤) (hsst : IsStrictlyStable A.c (closureIdeal ξ)) (α : Fin r → Fin N)
    (hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → (∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ¬ R ≤ ξ') →
      TransverseCutWithBoundaryIdeals A.F.π ξ R (fun i => E (α i)) 0)
    (hdeep : ∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ξ' ∈ l)
    {I₂ : IdealSheaf k A.K} {F₂ : TorusVarietyWithBoundary k A.K A.j} {c₂ : PresentationChain F₂ F₂.X} {pp₂ : BoundaryIdealPrincipal F₂} (hS : PartialPrincipalization A φ l ξ I₂ F₂ c₂ pp₂) :
    ∃ (FP : TorusVarietyWithBoundary k A.K A.j) (cP : PresentationChain FP FP.X) (ppP : BoundaryIdealPrincipal FP) (J : IdealSheaf k A.K),
      FP.X = {R ∈ F₂.X | pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R} ∧ BallAppending.IsLocalization F₂ FP c₂ cP unitIdeal ∧
      (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP).IsStable J ∧ (∀ R ∈ FP.X, (1 : A.K) ∈ pullback A.space φ R → (1 : A.K) ∈ J R) ∧
      (∀ R ∈ normalizedBlowup FP.X J, R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R) ∧
      ∀ R ∈ FP.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsMonomialIdeal F₂.π J R := by
  have hX := A.F.var
  have hW := F₂.var
  have hσ : A.IsStable (prodClosureIdeals l) := isStable_prodClosureIdeals hSO A l fun ξ' h => (hl ξ' h).2.2.1
  have hφ : A.IsStable φ := hset.1.phi
  have hkp := hLK A I₂ F₂ c₂ pp₂ hS.loc
  have hσ₂ : (withFrame A F₂ c₂ pp₂).IsStable (pullback A.space (prodClosureIdeals l)) := hkp.2.1 _ hσ
  have hφ₂ : (withFrame A F₂ c₂ pp₂).IsStable (pullback A.space φ) := hkp.2.1 _ hφ
  have hσ₂I : IsCoherentIdeal F₂.X (pullback A.space (prodClosureIdeals l)) := hσ₂.1.1
  have hφ₂I : IsCoherentIdeal F₂.X (pullback A.space φ) := hφ₂.1.1
  have hφ₂P : IsStablePrincipal (withFrame A F₂ c₂ pp₂) (pullback A.space φ) := hkp.2.2.1 _ ⟨hφ, fun R hR => (hset.2 R hR).1⟩
  have hpre := hkp.2.2.2.2.2.2 N E φ hset.1 hS.iso
  have hleo := hI.le_open (isOpenIn_self hV hW) hφ₂I hσ₂I
  have hone : normalizedBlowup F₂.X unitIdeal = F₂.X := normalizedBlowup_unitIdeal hB hV hI hN hW F₂.idl
  have hξ₂ := hS.xi
  obtain ⟨FP, cP, hXP, hlocP, ppP⟩ := hLE (withFrame A F₂ c₂ pp₂) unitIdeal {R ∈ F₂.X | pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R}
    (isStable_unitIdeal hSO _) (by show IsOpenIn _ (normalizedBlowup F₂.X unitIdeal); rw [hone]; exact hleo.1) ⟨ξ, hξ₂⟩
    (hleo.2 F₂.G F₂.inv hφ₂.1.2.1 hσ₂.1.2.1)
  have hkpP := hLK (withFrame A F₂ c₂ pp₂) unitIdeal FP cP ppP hlocP
  have hRP : ∀ R ∈ FP.X, R ∈ F₂.X ∧ pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R := fun R h => by
    rw [hXP] at h
    exact h
  have pself : ∀ J₂ : IdealSheaf k A.K, IsCoherentIdeal F₂.X J₂ → ∀ R ∈ FP.X, pullback F₂.X J₂ R = J₂ R :=
    fun J₂ hJ₂ R h => hI.pull_self hW hJ₂ (hRP R h).1
  have piP : ∀ R ∈ FP.X, FP.π R = F₂.π R := fun R h => by
    rw [hlocP.π_eq R h]
    exact hI.pull_self hW F₂.idl (hRP R h).1
  have pi₂ : ∀ R ∈ F₂.X, F₂.π R = A.boundaryIdeal R := hkp.2.2.2.1
  have hunit₂ : ∀ R ∈ F₂.X, (1 : A.K) ∈ pullback A.space φ R ↔ R ∈ A.space ∧ (1 : A.K) ∈ φ R := hpre.2.1
  have hξP : ξ ∈ FP.X := by
    rw [hXP]
    exact hξ₂
  have hcodP := hkpP.1 m s (hkp.1 m s hcod hsm).1 (hkp.1 m s hcod hsm).2
  have hsh : StratumHypotheses (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP) ξ r 0 (fun i => pullback F₂.X (pullback A.space (E (α i))))
      (pullback F₂.X (pullback A.space φ)) (pullback F₂.X (pullback A.space (prodClosureIdeals l))) := by
    refine ⟨hξP, hne, hkpP.2.2.2.2.2.1 ξ hξ₂.1 hξP (hkp.2.2.2.2.2.1 ξ hξ hξ₂.1 hsst), hkpP.2.2.1 _ hφ₂P,
      ?_, ⟨hkpP.2.1 _ hσ₂, fun R hR => ?_⟩, fun R hR => ?_,
      fun i => hkpP.2.2.1 _ (hkp.2.2.1 _ ⟨hset.1.st (α i), fun R hR => (hset.2 R hR).2 (α i)⟩),
      ?_, Or.inl rfl, ?_, hUS.2 _ FP cP ppP hS.usnc hlocP⟩
    · rw [pself _ hφ₂I ξ hξP]
      exact (hunit₂ ξ hξ₂.1).2 ⟨hξ, hξφ⟩
    · obtain ⟨g, hg⟩ := hS.princ R (hRP R hR).1
      exact ⟨g, by rw [pself _ hσ₂I R hR, ← addIdeal_eq_left (hRP R hR).2 (spanIn_pullback _ _ _), hg]⟩
    · rw [pself _ hφ₂I R hR, pself _ hσ₂I R hR]
      exact (hRP R hR).2
    · intro R hR hle h1
      rw [pself _ hφ₂I R hR] at h1
      obtain ⟨hRX, hRφ⟩ := (hunit₂ R (hRP R hR).1).1 h1
      have hc := hcut R hRX hle hRφ fun ξ' r' hr hst hle' =>
        hS.pullbackNotSubsetProdClosure R (hRP R hR).1 ξ' (hdeep ξ' r' hr hst) hle' (hRP R hR).2
      refine transverseCutWithBoundaryIdeals_congr ?_ (fun i => ?_) hc
      · show FP.π R = A.F.π R
        rw [piP R hR, pi₂ R (hRP R hR).1, boundaryIdeal_eq_frame_boundaryIdeal hI A hRX]
      · have hEi : IsCoherentIdeal F₂.X (pullback A.space (E (α i))) := (hkp.2.1 _ (hset.1.st (α i))).1.1
        show pullback F₂.X (pullback A.space (E (α i))) R = E (α i) R
        rw [pself _ hEi R hR, hI.pull_self hX (hset.1.st (α i)).1.1 hRX]
    · intro R hR h1
      rw [pself _ hσ₂I R hR] at h1
      refine ⟨isSimpleNormalCrossingsAt_congr ?_ (hS.sncOfPullbackProper R (hRP R hR).1 h1), rfl⟩
      show FP.π R = A.boundaryIdeal R
      rw [piP R hR, pi₂ R (hRP R hR).1]
  obtain ⟨J, hJ, hJ1, hJsnc, hJmono⟩ :=
    hLS (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP) ξ r 0 m s _ _ _ hsh rfl (by omega) hcodP.1 hcodP.2
  refine ⟨FP, cP, ppP, J, hXP, hlocP, hJ, ?_, ?_, ?_⟩
  · intro R hR h1
    exact hJ1 R hR (by rw [pself _ hφ₂I R hR]; exact h1)
  · intro R hR hle
    have hvP := hN.var FP.var hJ.1.1
    have hRl : BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hvP.1 hR
    obtain ⟨R₂, hR₂, hd⟩ := hvP.2.1.1 R hR
    have e1 : pullback FP.X FP.π R = pullback F₂.X F₂.π R :=
      ((hLF (withFrame A F₂ c₂ pp₂) unitIdeal FP cP hlocP).2.2.2.1 R hRl ⟨R₂, hR₂, hd⟩).1
    have e2 : pullback F₂.X F₂.π R = A.boundaryIdeal R :=
      ((hLF A I₂ F₂ c₂ hS.loc).2.2.2.1 R hRl ⟨R₂, (hRP R₂ hR₂).1, hd⟩).1
    exact isSimpleNormalCrossingsAt_congr (e1.trans e2).symm (hJsnc R hR hle)
  · intro R hR hsub
    have h := hJmono R hR (by rw [pself _ hσ₂I R hR, pself _ hφ₂I R hR]; exact hsub)
    exact isMonomialIdeal_congr (piP R hR).symm rfl h

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction

end PartialPrincipalizationLocalization

section LogRegularityOfPartialPrincipalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_stableIdeal_isLogRegular_of_partialPrincipalization (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hG : GradedSubalgebraProperties k)
    (hSO : StableUnderIdealOps k) (hStrictlyStableIdealProperties : StrictlyStableIdealProperties k) (hMonomialIdealProperties : MonomialIdealProperties k) (hCS : ExtendFromInvariantOpenIsStable k) (hLF : LocalizationProperties k) (hLK : LocalizationPreservesProperties k)
    (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (hset : IsPrincipalBoundaryComponentIdeals A φ E) (hl : DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ)
    {I₂ : IdealSheaf k A.K} {F₂ : TorusVarietyWithBoundary k A.K A.j} {c₂ : PresentationChain F₂ F₂.X} {pp₂ : BoundaryIdealPrincipal F₂} (hS : PartialPrincipalization A φ l ξ I₂ F₂ c₂ pp₂)
    {FP : TorusVarietyWithBoundary k A.K A.j} {cP : PresentationChain FP FP.X} {ppP : BoundaryIdealPrincipal FP} {J : IdealSheaf k A.K}
    (hXP : FP.X = {R ∈ F₂.X | pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R}) (hlocP : BallAppending.IsLocalization F₂ FP c₂ cP unitIdeal)
    (hJ : (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP).IsStable J) (hJ1 : ∀ R ∈ FP.X, (1 : A.K) ∈ pullback A.space φ R → (1 : A.K) ∈ J R)
    (hJsnc : ∀ R ∈ normalizedBlowup FP.X J, R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R)
    (hJmono : ∀ R ∈ FP.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsMonomialIdeal F₂.π J R) :
    ∃ Jb : IdealSheaf k A.K, (withFrame A F₂ c₂ pp₂).IsStable Jb ∧ (∀ R ∈ F₂.X, (1 : A.K) ∈ pullback A.space φ R → (1 : A.K) ∈ Jb R) ∧
      ∀ R₃ ∈ normalizedBlowup F₂.X Jb, ∀ ξ'', (ξ'' = ξ ∨ ξ'' ∈ l) → R₃ ≤ ξ'' → IsLogRegular A.boundaryIdeal R₃ := by
  have hX := A.F.var
  have hW := F₂.var
  have hσ : A.IsStable (prodClosureIdeals l) := isStable_prodClosureIdeals hSO A l fun ξ' h => (hl ξ' h).2.2.1
  have hφ : A.IsStable φ := hset.1.phi
  have hkp := hLK A I₂ F₂ c₂ pp₂ hS.loc
  have hσ₂ : (withFrame A F₂ c₂ pp₂).IsStable (pullback A.space (prodClosureIdeals l)) := hkp.2.1 _ hσ
  have hφ₂ : (withFrame A F₂ c₂ pp₂).IsStable (pullback A.space φ) := hkp.2.1 _ hφ
  have hσ₂I : IsCoherentIdeal F₂.X (pullback A.space (prodClosureIdeals l)) := hσ₂.1.1
  have hφ₂I : IsCoherentIdeal F₂.X (pullback A.space φ) := hφ₂.1.1
  have hpre := hkp.2.2.2.2.2.2 N E φ hset.1 hS.iso
  have hunit₂ : ∀ R ∈ F₂.X, (1 : A.K) ∈ pullback A.space φ R ↔ R ∈ A.space ∧ (1 : A.K) ∈ φ R := hpre.2.1
  have pi₂ : ∀ R ∈ F₂.X, F₂.π R = A.boundaryIdeal R := hkp.2.2.2.1
  have hRP : ∀ R ∈ FP.X, R ∈ F₂.X ∧ pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R := fun R h => by rw [hXP] at h; exact h
  have hξ₂ := hS.xi
  have hξP : ξ ∈ FP.X := by rw [hXP]; exact hξ₂
  obtain ⟨hJb, -, hnbl⟩ := hCS (withFrame A F₂ c₂ pp₂) FP cP hlocP J hJ
  have hJbI : IsCoherentIdeal F₂.X (extendFromOpen FP.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J)) := hJb.1.1
  have snc2 : ∀ R ∈ F₂.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsSimpleNormalCrossingsAt A.boundaryIdeal R := by
    intro R hR hsub
    by_cases h1 : (1 : A.K) ∈ pullback A.space (prodClosureIdeals l) R
    · obtain ⟨hRX, hRφ⟩ := (hunit₂ R hR).1 (hsub h1)
      exact isSimpleNormalCrossingsAt_congr (boundaryIdeal_eq_frame_boundaryIdeal hI A hRX) (isSimpleNormalCrossingsAt_of_one_mem hset.1 hRX hRφ)
    · exact hS.sncOfPullbackProper R hR h1
  have good2 : ∀ R ∈ F₂.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsLogRegular F₂.π R :=
    fun R hR hsub => isLogRegular_congr (pi₂ R hR) (isLogRegular_of_isSimpleNormalCrossingsAt (snc2 R hR hsub))
  have hleo := hI.le_open (isOpenIn_self hV hW) hσ₂I hφ₂I
  have hFPopen : IsOpenIn FP.X F₂.X := by
    have h := hlocP.op; rw [normalizedBlowup_unitIdeal hB hV hI hN hW F₂.idl] at h; exact h
  have hV₀open : IsOpenIn (FP.X ∩ {R ∈ F₂.X | pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R}) F₂.X := hV.inter hFPopen hleo.1
  have hAminv := hleo.2 F₂.G F₂.inv hσ₂.1.2.1 hφ₂.1.2.1
  have hFPinv : F₂.G.IsCoveredByGradedCharts FP.X := by have h := FP.inv; rw [hlocP.G_eq] at h; exact h
  have hV₀inv := hG.interInv A.K A.j F₂.G _ _ hFPinv hAminv
  have eπ : ∀ R ∈ FP.X, pullback FP.X FP.π R = pullback F₂.X F₂.π R := fun R hR => by
    rw [hI.pull_self FP.var FP.idl hR, hlocP.π_eq R hR]
  have qV₀ : ∀ I : IdealSheaf k A.K, cP.IsStableIdeal FP.X I →
      F₂.IsAdmissibleIdeal (FP.X ∩ {R ∈ F₂.X | pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R}) I := by
    intro I hQ
    refine ⟨isCoherentIdeal_of_subset hQ.1.1 Set.inter_subset_left, ?_, fun R hR => ?_⟩
    · have h := hQ.1.2.1; rw [hlocP.G_eq] at h; exact isHomogeneousIdeal_of_subset h Set.inter_subset_left
    · rw [← eπ R hR.1]; exact hQ.1.2.2 R hR.1
  have hiclSt : cP.IsStableIdeal FP.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) := ((hStrictlyStableIdealProperties (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP)).2.1 J hJ).1
  have hξAm : pullback A.space (prodClosureIdeals l) ξ ⊆ pullback A.space φ ξ :=
    (subset_of_isCoherentIdeal hI hV hW hσ₂I hξ₂.1).trans (subset_of_one_mem_of_spanIn_eq (spanIn_pullback _ _ _) ((hunit₂ ξ hξ₂.1).2 ⟨hξ, hξφ⟩))
  have hmonoIcl := (hMonomialIdealProperties (withFrame A F₂ c₂ pp₂)).1 _ J hV₀open hV₀inv (fun R h => good2 R h.2.1 h.2.2) (qV₀ J hJ)
    (fun R h => hJmono R h.1 h.2.2)
  have hmonoCl := (hMonomialIdealProperties (withFrame A F₂ c₂ pp₂)).2.1 _ _ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) hleo.1 hAminv (fun R h => good2 R h.1 h.2)
    ⟨Set.inter_subset_right, hV₀open.2⟩ hV₀inv ⟨ξ, hξP, hξ₂.1, hξAm⟩ (qV₀ _ hiclSt) hmonoIcl
  have mono : ∀ R ∈ F₂.X, pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R → IsMonomialIdeal F₂.π (extendFromOpen FP.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J)) R := by
    intro R hR hsub
    refine isMonomialIdeal_congr rfl ?_ (hmonoCl R ⟨hR, hsub⟩)
    ext f
    constructor
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun R' hR' hle => hf R' hR'.1 hle⟩
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun R' hR' hle => hf R' ⟨hR', mem_of_le_of_isOpenIn hB hV hW hleo.1 ⟨hR, hsub⟩ (hRP R' hR').1 hle⟩ hle⟩
  refine ⟨extendFromOpen FP.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J), hJb, ?_, ?_⟩
  · intro R hR h1
    refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
    have h1' : (1 : A.K) ∈ pullback A.space φ R' := by
      rw [hI.gen hW hφ₂I hR (hRP R' hR').1 hle]; exact subset_spanIn _ h1
    exact hIc.span.2.2.1 (subset_spanIn _ (hJ1 R' hR' h1'))
  · intro R₃ hR₃ ξ'' hξ'' hle
    have hv := hN.var hW hJbI
    obtain ⟨R₂, hR₂, hd⟩ := hv.2.1.1 R₃ hR₃
    have hR₃l : BirationalSubalgebras.IsLocalSubalgebra R₃ := isLocalSubalgebra_of_mem hB hV hv.1 hR₃
    have e3 : pullback F₂.X F₂.π R₃ = A.boundaryIdeal R₃ := ((hLF A I₂ F₂ c₂ hS.loc).2.2.2.1 R₃ hR₃l ⟨R₂, hR₂, hd⟩).1
    rcases hS.split R₂ hR₂ with hAp | hAm
    · rcases hξ'' with rfl | hξl
      · have hR₃P : R₃ ∈ normalizedBlowup FP.X J := by
          rw [hnbl]; exact ⟨hR₃, R₂, by rw [hXP]; exact ⟨hR₂, hAp⟩, hd⟩
        exact isLogRegular_of_isSimpleNormalCrossingsAt (hJsnc R₃ hR₃P hle)
      · exact absurd hAp (hS.pullbackNotSubsetProdClosure R₂ hR₂ ξ'' hξl (hd.1.trans hle))
    · have hg := ((hMonomialIdealProperties (withFrame A F₂ c₂ pp₂)).2.2.1 _ hJb.1 R₂ hR₂ (good2 R₂ hR₂ hAm) (mono R₂ hR₂ hAm)).2 R₃ hR₃ hd
      exact isLogRegular_congr e3.symm hg

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction

end LogRegularityOfPartialPrincipalization
