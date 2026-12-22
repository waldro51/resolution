module

public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.StratumResolution
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MulSumPowIdealCoherence
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularityOfPartialPrincipalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ProductIdealPrincipality
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties

@[expose] public section

section CodimZeroStratumResolution

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
universe u

theorem stratumResolutionOfCodimZero_of_hasRelativeResolution {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hSO : StableUnderIdealOps k) (hRE : ExistsRestrictionToClosure k) (hRestrictResolvable : RestrictionIsResolvableOfCoherent k) (hRS : StableIdealsRestrict k)
    (hES : SncModelOfResolvable k) (hSG : RestrictionLogRegularNearNbhd k) (hGS : SncOnFiniteChartCover k) (hStrictlyStableIdeal : StrictlyStableIdealProperties k) (hCB : TransverseCutProperties k)
    (hMonomialIdeal : MonomialIdealProperties k) (hAll : ∀ B : LocalizedFrame k, B.HasRelativeResolution) : StratumResolutionOfCodimZero k := by
  intro A ξ r c m s E φ σ hS hc0 hcod hsm
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨affineChart, hA0, hξA0, -⟩ := hV.pt hX hS.mem
  have hξloc : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξA0).1
  obtain ⟨K', _, _, ρ, hρ⟩ := exists_isResidueMap hB ξ hξloc
  have hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c :=
    fun R hR hRξ h1 => isCutOutByBoundary_of_transverseCutWithBoundaryIdeals (hS.cut R hR hRξ h1)
  have hφI : IsCoherentIdeal A.space φ := hS.phi.1.1.1
  have hσI : IsCoherentIdeal A.space σ := hS.sig.1.1.1
  obtain ⟨F', c', pp, hres⟩ := hRE A ξ K' ρ φ r c hS.mem hρ hS.inv hS.phi hS.unit hcut hS.usnc
  let B : LocalizedFrame k := ⟨K', A.j, F', c', pp⟩
  have hBE : B.HasRelativeResolution := hAll B
  have hRS' := hRS A K' F' c' ξ ρ φ hres hS.phi.1 hS.inv
  have hσst : B.IsStable (restrictIdeal A.space ρ σ) := hRS'.1 σ hS.sig.1 fun R hR f hf =>
    mem_radicalIn_of_mem (subset_of_isCoherentIdeal hV hI hX hσI hR (hS.le R hR hf)) (hS.le R hR hf)
  have hSG' := hSG A ξ r c E φ σ K' F' c' ρ hS hres
  have hσP : IsStablePrincipal B (restrictIdeal A.space ρ σ) := ⟨hσst, fun R hR => (hSG'.1 R hR).1⟩
  obtain ⟨J', hJ'st, hJ'P, hJ'd⟩ : ∃ J', B.IsStable J' ∧ (c = 0 → ∀ R ∈ B.space, IsPrincipalAt J' R) ∧
      (c ≠ 0 → ∃ y : Fin c → A.K, IsMinimalGenerators ξ y ∧ J' = minorsIdeal A.space ρ y ∧ ∀ O, GlobalPresentations.IsAffineChart O → spec O ⊆ A.space →
        O ≤ ξ → IsGeneratedOn (GlobalPresentations.normalization (residueImage ρ O)) (minorsIdeal A.space ρ y)
          (mulInverseIdeal (GlobalPresentations.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))) := by
    by_cases hc : c = 0
    · exact ⟨unitIdeal, isStable_unitIdeal hV hI hStrictlyStableIdeal B, fun _ R _ => isPrincipalAt_unitIdeal R, fun h => absurd hc h⟩
    · exact absurd hc0 hc
  have hgood : ∀ R ∈ B.space, (1 : B.K) ∉ restrictIdeal A.space ρ σ R → IsLogRegular B.F.π R ∧ IsPrincipalAt J' R := by
    intro R hR h1
    have h := (hSG'.1 R hR).2 h1
    exact ⟨h.1, hJ'P h.2 R hR⟩
  obtain ⟨a, ha, hanbl, hamono⟩ := hES B J' (restrictIdeal A.space ρ σ) hBE hJ'st hσP hgood
  have hXB : IsNormalSeparatedVariety F'.X := F'.var
  have haI : IsCoherentIdeal F'.X a := ha.1.1
  have ha1 : B.IsStable (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) := ((hStrictlyStableIdeal B).2.1 a ha).1
  have hnbl : normalizedBlowup F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) = normalizedBlowup F'.X a :=
    hN2.icl hXB (hIc.idl haI) haI fun R _ => (hIc.span (R := R) (I := a R)).2.2.2
  have hgl := hGS A ξ r c E φ σ K' F' c' ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) hS hres ha1.1 (by
      rw [hnbl]; exact fun T hT => (hanbl T hT).1) (by
      by_cases hc : c = 0
      · exact Or.inl hc
      · obtain ⟨y, hy, rfl, hgen⟩ := hJ'd hc
        refine Or.inr ⟨y, hy, ?_, hJ'st.1.1, hgen⟩
        rw [hnbl]; exact fun T hT => (hanbl T hT).2)
  obtain ⟨s₁, d, e, hsnc⟩ := hgl
  have hSO' := hSO K' A.j F' c'
  have hπ'st : B.IsStable F'.π := hSO'.1
  have hPst : B.IsStable (mulIdeal (powIdeal F'.π s₁) (powIdeal (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) d)) :=
    (hSO'.2 _ _ ((hSO'.2 _ _ hπ'st hπ'st).2.2 s₁) ((hSO'.2 _ _ ha1 ha1).2.2 d)).2.1
  obtain ⟨hJ0st, hJ0sst, hJ0cl⟩ := hRS'.2 _ hPst
  set P := mulIdeal (powIdeal F'.π s₁) (powIdeal (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) d) with hPdef
  set J0 := preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal P) with hJ0def
  have hJ0I : IsCoherentIdeal A.space J0 := hJ0st.1.1
  have hclI : IsCoherentIdeal A.space (closureIdeal ξ) := (hI.closure hX hS.mem hS.ne).1
  have hCoherentE : ∀ i, IsCoherentIdeal A.space (E i) := fun i => (hS.E_st i).1.1.1
  have hX2I : IsCoherentIdeal A.space (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) :=
    (hI.ops (hI.ops ((hI.ops hJ0I hJ0I).2.2.1 e) hclI).1 ((hI.ops hJ0I hJ0I).2.2.1 (e + 2 * e))).2.1
  have hX1I := isCoherentIdeal_addIdeal_sumIdeal hV hI hX E hCoherentE hX2I
  have hJI : IsCoherentIdeal A.space (mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := (hI.ops hJ0I hX1I).1
  have hSBA := hStrictlyStableIdeal A
  have hJ0ss : IsStrictlyStable A.c J0 := hJ0sst
  have hsst : IsStrictlyStable A.c (mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := by
    have hops := hSBA.2.2.2.2.1
    have hEs : IsStrictlyStable A.c (sumIdeal E) := hSBA.2.2.2.2.2.1 r E fun i => hSBA.2.2.1 _ (hS.E_st i)
    have h2 : IsStrictlyStable A.c (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) :=
      (hops _ _ (hops _ _ ((hops _ _ hJ0ss hJ0ss).2.2 e) hS.inv).1 ((hops _ _ hJ0ss hJ0ss).2.2 (e + 2 * e))).2.1
    exact (hops _ _ hJ0ss (hops _ _ hEs h2).2.1).1
  have hπφ : ∀ R ∈ A.space, A.F.π R ⊆ radicalIn R (J0 R) := by
    intro R hR f hf
    have hpull : pullback A.space A.F.π R = A.F.π R := hI.pull_self hX A.F.idl hR
    have h1 : f ∈ radicalIn R (φ R) := hS.phi.1.1.2.2 R hR (by rw [hpull]; exact hf)
    obtain ⟨hfR, n, hn⟩ := h1
    rw [spanIn_eq_self_of_isCoherentIdeal hV hI hX hφI hR] at hn
    obtain ⟨-, n', hn'⟩ := (hJ0cl R hR).2 hn
    refine ⟨hfR, n * n', ?_⟩
    rw [pow_mul]; exact hn'
  have hcos := isCosupportedIn_mulSumPowIdeal hV hI hX (E := sumIdeal E) e (2 * e) hJ0I hπφ hclI hX1I
  have hJst : A.IsStable (mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) := hSBA.1 _ hJI hcos hsst
  have hone : ∀ R ∈ A.space, (1 : A.K) ∈ J0 R → (1 : A.K) ∈ mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e) R :=
    fun R _ h => one_mem_mulSumPowIdeal e (2 * e) h
  have hφ1 : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → (1 : A.K) ∈ J0 R := fun R hR h =>
    one_mem_of_one_mem_radicalIn (spanIn_eq_self_of_isCoherentIdeal hV hI hX hJ0I hR) ((hJ0cl R hR).2 h)
  have hmono1 : ∀ R ∈ A.space, (1 : A.K) ∈ J0 R → IsMonomialIdeal A.F.π (mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e)) R :=
    fun R hR h => isMonomialIdeal_of_one_mem (subset_of_isCoherentIdeal hV hI hX A.F.idl hR) (subset_of_isCoherentIdeal hV hI hX hJI hR)
      (spanIn_eq_self_of_isCoherentIdeal hV hI hX hJI hR) (hone R hR h)
  refine ⟨mulSumPowIdeal J0 (sumIdeal E) (closureIdeal ξ) e (2 * e), hJst, fun R hR h => hone R hR (hφ1 R hR h), hsnc, ?_⟩
  intro R hR hle
  by_cases hσ1 : (1 : A.K) ∈ σ R
  · exact hmono1 R hR (hφ1 R hR (hle hσ1))
  by_cases hRξ : R ≤ ξ
  swap
  · exact hmono1 R hR ((hJ0cl R hR).1 ⟨R.one_mem, fun h => absurd h hRξ⟩)
  obtain ⟨hR'X, hclM, hsumM, hσπ, hpre⟩ := hSG'.2 R hR hRξ hσ1
  have hσ' := hσπ hle
  have hgoodR' : IsLogRegular F'.π (residueImage ρ R) := by
    by_cases h : (1 : K') ∈ restrictIdeal A.space ρ σ (residueImage ρ R)
    · exact F'.reg _ hR'X (hσ' h)
    · exact ((hSG'.1 _ hR'X).2 h).1
  have hMB := hMonomialIdeal B
  have haM : IsMonomialIdeal F'.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) (residueImage ρ R) := hamono _ hR'X hσ'
  have hπM : IsMonomialIdeal F'.π F'.π (residueImage ρ R) := hMB.2.2.2.2.1 F'.π hπ'st.1 _ hR'X (pp _ hR'X)
  have hops' := hMB.2.2.2.1 _ hR'X
  have hPM : IsMonomialIdeal F'.π P (residueImage ρ R) :=
    (hops' _ _ ((hops' _ _ hπM hπM).2.2 s₁) ((hops' _ _ haM haM).2.2 d)).1
  have hiPM : IsMonomialIdeal F'.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal P) (residueImage ρ R) := (hMB.2.2.1 P hPst.1 _ hR'X hgoodR' hPM).1
  have hJ0M : IsMonomialIdeal A.F.π J0 R := hpre _ (hIc.idl hPst.1.1) hiPM
  have hopsA := (hMonomialIdeal A).2.2.2.1 R hR
  have h2 : IsMonomialIdeal A.F.π (addIdeal (mulIdeal (powIdeal J0 e) (closureIdeal ξ)) (powIdeal J0 (e + 2 * e))) R :=
    (hopsA _ _ (hopsA _ _ ((hopsA _ _ hJ0M hJ0M).2.2 e) hclM).1 ((hopsA _ _ hJ0M hJ0M).2.2 (e + 2 * e))).2.1
  exact (hopsA _ _ hJ0M (hopsA _ _ hsumM h2).2.1).1

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end CodimZeroStratumResolution

section InsertedStratum

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable [Desingularization.LogResolution.FFiniteCharPos k]
theorem exists_stableIdeal_snc_of_partialPrincipalization (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hSO : StableUnderIdealOps k) (hLE : ExistsLocalization k)
    (hLF : LocalizationProperties k) (hUS : SncWhereRadiusIsUnitPreserved k) (hLK : LocalizationPreservesProperties k) (hLS : StratumResolutionOfCodimZero k)
    (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (r m s : ℕ) (hset : IsPrincipalBoundaryComponentIdeals A φ E) (hl : DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ)
    (hcod : A.HasCodimLE m) (hsm : A.ResolvedForSmaller m s) (hsr : s < r) (hne : ξ ≠ ⊤) (hsst : IsStrictlyStable A.c (closureIdeal ξ)) (α : Fin r → Fin N)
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
  have hRP : ∀ R ∈ FP.X, R ∈ F₂.X ∧ pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R := fun R h => by rw [hXP] at h; exact h
  have pself : ∀ J₂ : IdealSheaf k A.K, IsCoherentIdeal F₂.X J₂ → ∀ R ∈ FP.X, pullback F₂.X J₂ R = J₂ R :=
    fun J₂ hJ₂ R h => hI.pull_self hW hJ₂ (hRP R h).1
  have piP : ∀ R ∈ FP.X, FP.π R = F₂.π R := fun R h => by
    rw [hlocP.π_eq R h]; exact hI.pull_self hW F₂.idl (hRP R h).1
  have pi₂ : ∀ R ∈ F₂.X, F₂.π R = A.boundaryIdeal R := hkp.2.2.2.1
  have hunit₂ : ∀ R ∈ F₂.X, (1 : A.K) ∈ pullback A.space φ R ↔ R ∈ A.space ∧ (1 : A.K) ∈ φ R := hpre.2.1
  have hξP : ξ ∈ FP.X := by rw [hXP]; exact hξ₂
  have hcodP := hkpP.1 m s (hkp.1 m s hcod hsm).1 (hkp.1 m s hcod hsm).2
  have hsh : StratumHypotheses (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP) ξ r 0 (fun i => pullback F₂.X (pullback A.space (E (α i))))
      (pullback F₂.X (pullback A.space φ)) (pullback F₂.X (pullback A.space (prodClosureIdeals l))) := by
    refine ⟨hξP, hne, hkpP.2.2.2.2.2.1 ξ hξ₂.1 hξP (hkp.2.2.2.2.2.1 ξ hξ hξ₂.1 hsst), hkpP.2.2.1 _ hφ₂P,
      ?_, ⟨hkpP.2.1 _ hσ₂, fun R hR => ?_⟩, fun R hR => ?_,
      fun i => hkpP.2.2.1 _ (hkp.2.2.1 _ ⟨hset.1.st (α i), fun R hR => (hset.2 R hR).2 (α i)⟩),
      ?_, Or.inl rfl, ?_, hUS.2 _ FP cP ppP hS.usnc hlocP⟩
    · rw [pself _ hφ₂I ξ hξP]; exact (hunit₂ ξ hξ₂.1).2 ⟨hξ, hξφ⟩
    · obtain ⟨g, hg⟩ := hS.princ R (hRP R hR).1
      exact ⟨g, by rw [pself _ hσ₂I R hR, ← addIdeal_eq_left (hRP R hR).2 (spanIn_pullback _ _ _), hg]⟩
    · rw [pself _ hφ₂I R hR, pself _ hσ₂I R hR]; exact (hRP R hR).2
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
  obtain ⟨J, hJ, hJ1, hJsnc, hJmono⟩ := hLS (withFrame (withFrame A F₂ c₂ pp₂) FP cP ppP) ξ r 0 m s _ _ _ hsh rfl hcodP.1 hcodP.2
  refine ⟨FP, cP, ppP, J, hXP, hlocP, hJ, ?_, ?_, ?_⟩
  · intro R hR h1; exact hJ1 R hR (by rw [pself _ hφ₂I R hR]; exact h1)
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

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
universe u

theorem existsStableIdealSncAlongInsertedStratum {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupUniversalProperties k) (hIc : IntegralClosureProperties k) (hG : GradedSubalgebraProperties k) (hSO : StableUnderIdealOps k) (hStrictlyStableIdeal : StrictlyStableIdealProperties k) (hLE : BallAppending.ExistsLocalization k)
    (hLF : BallAppending.LocalizationProperties k) (hLK : LocalizationPreservesProperties k) (hModelIsBlowupOfFrame : ModelIsBlowupOfFrame k) (hCS : ExtendFromInvariantOpenIsStable k) (hMonomialIdeal : MonomialIdealProperties k) (hLR : LogResolutionOfLogRegularLocus k)
    (hUS : SncWhereRadiusIsUnitPreserved k) (hStratumClosureProperties : StratumClosureProperties k) (hLS : StratumResolutionOfCodimZero k) : ExistsStableIdealSncAlongInsertedStratum k := by
  intro A φ N E D ξ r m s hset hcod hsm hstrat hsr hD hDh hdeep
  by_cases hcase : ∃ ξ' ∈ D, ξ ≤ ξ'
  · have hone := normalizedBlowup_unitIdeal hB hV hI hN A.F.var A.F.idl
    refine ⟨unitIdeal, isStable_unitIdeal hSO A, fun R hR _ => by rw [hone]; exact hR, ?_⟩
    intro ξ'' hξ'' R hR hle
    rw [hone] at hR
    obtain ⟨ξ', hξ'D, hle'⟩ : ∃ ξ' ∈ D, R ≤ ξ' := by
      rcases Set.mem_insert_iff.1 hξ'' with rfl | h
      · obtain ⟨ξ', h1, h2⟩ := hcase; exact ⟨ξ', h1, hle.trans h2⟩
      · exact ⟨ξ'', h, hle⟩
    exact isSimpleNormalCrossingsAt_congr (boundaryIdeal_eq_frame_boundaryIdeal hI A hR) ((hDh ξ' hξ'D).2 R hR hle')
  push Not at hcase
  have hmem : ∀ ξ', ξ' ∈ hD.toFinset.toList ↔ ξ' ∈ D := by simp
  have hr0 : 0 < r := by omega
  obtain ⟨hne, hsst, -, -, α, hcut⟩ := hStratumClosureProperties A φ N E ξ r hset.1 hstrat hr0
  have hl : DeeperStrataConditions A φ hD.toFinset.toList := by
    intro ξ' h
    rw [hmem] at h
    obtain ⟨⟨r', hr', hst'⟩, hsnc⟩ := hDh ξ' h
    obtain ⟨-, -, hcl, hmono, -⟩ := hStratumClosureProperties A φ N E ξ' r' hset.1 hst' hr'
    exact ⟨hst'.1, hst'.2.1, hcl, hmono, hsnc⟩
  have hξ := hstrat.1
  have hξφ := hstrat.2.1
  obtain ⟨I₂, F₂, c₂, pp₂, hS⟩ := exists_partialPrincipalization hB hV hI hN hN2 hSO hMonomialIdeal hLR hLE hUS hLK A φ E _ ξ hset hl hξ hξφ
    fun ξ' h => hcase ξ' ((hmem ξ').1 h)
  obtain ⟨FP, cP, ppP, J, hXP, hlocP, hJ, hJ1, hJsnc, hJmono⟩ := exists_stableIdeal_snc_of_partialPrincipalization hB hV hI hN hSO hLE hLF hUS hLK hLS
    A φ E _ ξ r m s hset hl hξ hξφ hcod hsm hsr hne hsst α hcut (fun ξ' r' h1 h2 => (hmem ξ').2 (hdeep ξ' r' h1 h2)) hS
  obtain ⟨Jb, hJb, hJb1, hJbgood⟩ := exists_stableIdeal_isLogRegular_of_partialPrincipalization hB hV hI hN hIc hG hSO hStrictlyStableIdeal hMonomialIdeal hCS hLF hLK A φ E _ ξ hset hl hξ hξφ hS
    hXP hlocP hJ hJ1 hJsnc hJmono
  obtain ⟨⟨I₃, hI₃, hI₃eq⟩, -⟩ := hModelIsBlowupOfFrame A I₂ F₂ c₂ hS.loc hS.X_eq Jb hJb
  obtain ⟨I, hIst, hover, hres, hkeep, -⟩ := hLR A I₃ hI₃
  have hW := F₂.var
  refine ⟨I, hIst, ?_, ?_⟩
  · intro R hR h1
    have hR₂ : R ∈ F₂.X := by rw [hS.X_eq]; exact hS.iso R hR h1
    have h1φ : (1 : A.K) ∈ pullback A.space φ R := by rw [hI.pull_self A.F.var hset.1.phi.1.1 hR]; exact h1
    have hR₃ : R ∈ normalizedBlowup F₂.X Jb := (hN.of_princ hW hJb.1.1 hR₂).2
      ⟨1, eq_spanIn_one_of_one_mem (subset_of_isCoherentIdeal hI hV hW hJb.1.1 hR₂) (spanIn_eq_of_isCoherentIdeal hI hV hW hJb.1.1 hR₂) (hJb1 R hR₂ h1φ)⟩
    rw [← hI₃eq] at hR₃
    exact hkeep R hR₃ (isSimpleNormalCrossingsAt_congr (boundaryIdeal_eq_frame_boundaryIdeal hI A hR) (isSimpleNormalCrossingsAt_of_one_mem hset.1 hR h1))
  · intro ξ'' hξ'' R hR hle
    obtain ⟨R₃, hR₃, hd⟩ := hover R hR
    have hR₃' : R₃ ∈ normalizedBlowup F₂.X Jb := by rw [← hI₃eq]; exact hR₃
    have hor : ξ'' = ξ ∨ ξ'' ∈ hD.toFinset.toList := by
      rcases Set.mem_insert_iff.1 hξ'' with h | h
      · exact Or.inl h
      · exact Or.inr ((hmem _).2 h)
    exact hres R hR R₃ hR₃ hd (hJbgood R₃ hR₃' ξ'' hor (hd.1.trans hle))

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end InsertedStratum

section SncAboveRankInduction

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    IsOpenIn W W := ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem exists_localization_normalizedBlowup_of_isStable (hE : ExistsLocalization k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (A : LocalizedFrame k) (J : IdealSheaf k A.K) (hJ : A.IsStable J) :
    ∃ (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X) (pp : BoundaryIdealPrincipal F'), F'.X = normalizedBlowup A.space J ∧
      BallAppending.IsLocalization A.F F' A.c c' J := by
  have hv := hN.var A.F.var hJ.1.1
  obtain ⟨F', c', hX, hL, pp⟩ := hE A J (normalizedBlowup A.space J) hJ (isOpenIn_self hV hv.1) ⟨⊤, hV.top hv.1⟩
    (hv.2.2.2 A.F.G A.F.inv hJ.1.2.1)
  exact ⟨F', c', pp, hX, hL⟩

def SncAboveRank (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (s : ℕ) : Prop :=
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ r, s < r → IsStratumGenericPoint A φ ξ r → ∀ R ∈ normalizedBlowup A.space I, R ≤ ξ → GlobalPresentations.IsSimpleNormalCrossingsAt A.boundaryIdeal R

theorem sncAboveRank_of_sncAboveRank_withFrame (hK : LocalizationPreservesProperties k) (hM : ModelIsBlowupOfFrame k) (A : LocalizedFrame k) {N : ℕ} (φ J : IdealSheaf k A.K) (E : Fin N → IdealSheaf k A.K)
    (s : ℕ) (hP : IsBoundaryComponentIdeals A φ E) (hJ : IsIsoOffLocus A φ J) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X)
    (pp : BoundaryIdealPrincipal F') (hL : BallAppending.IsLocalization A.F F' A.c c' J) (hX : F'.X = normalizedBlowup A.space J)
    (hG : SncAboveRank (withFrame A F' c' pp) (pullback A.space φ) s) : SncAboveRank A φ s := by
  obtain ⟨I', hI', hiso, hSnc⟩ := hG
  obtain ⟨⟨I, hI, hnbl⟩, -⟩ := hM A J F' c' hL hX I' hI'
  have hk := hK A J F' c' pp hL
  obtain ⟨-, hiff, hstr⟩ := hk.2.2.2.2.2.2 N E φ hP hJ
  refine ⟨I, hI, ?_, ?_⟩
  · intro R hR h1
    rw [hnbl]
    have hRX : R ∈ F'.X := hX ▸ hJ R hR h1
    exact hiso R hRX ((hiff R hRX).2 ⟨hR, h1⟩)
  · intro ξ r hsr hξ R hR hle
    have hξX : ξ ∈ F'.X := hX ▸ hJ ξ hξ.1 hξ.2.1
    rw [hnbl] at hR
    have h := hSnc ξ r hsr ((hstr ξ r).2 ⟨hξX, hξ⟩) R hR hle
    exact (isSimpleNormalCrossingsAt_congr (hk.2.2.2.2.1 I' R hR hI'.1.1)).1 h

theorem isSimpleNormalCrossingsAt_of_isBoundaryComponentIdeals (A : LocalizedFrame k) {N : ℕ} {φ : IdealSheaf k A.K} {E : Fin N → IdealSheaf k A.K} (hP : IsBoundaryComponentIdeals A φ E) :
    ∀ R ∈ A.space, (1 : A.K) ∈ φ R → GlobalPresentations.IsSimpleNormalCrossingsAt A.F.π R := by
  intro R hR h1
  obtain ⟨C, -, hC, -⟩ := hP.loc R hR h1
  exact ⟨C, hC⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_foldr_mulIdeal (hO : StableUnderIdealOps k) (A : LocalizedFrame k) {b : IdealSheaf k A.K} :
    ∀ {L : List (IdealSheaf k A.K)}, (∀ J ∈ b :: L, A.IsStable J) → A.IsStable (L.foldr mulIdeal b)
  | [], h => h b (by simp)
  | a :: L, h => ((hO A.K A.j A.F A.c).2 a _ (h a (by simp))
      (isStable_foldr_mulIdeal hO A (L := L) fun J hJ => h J (by simp only [List.mem_cons] at hJ ⊢; tauto))).2.1

def SncStrataInvariant (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K)) :
    Prop :=
  IsPrincipalBoundaryComponentIdeals A φ E ∧ A.HasCodimLE m ∧ A.ResolvedForSmaller m s ∧ D.Finite ∧
  ∀ ξ' ∈ D, (∃ r', s < r' ∧ IsStratumGenericPoint A φ ξ' r') ∧ ∀ R ∈ A.space, R ≤ ξ' → GlobalPresentations.IsSimpleNormalCrossingsAt A.F.π R

def remainingStrata (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (s : ℕ) (D : Set (Subalgebra k A.K)) : Set (Subalgebra k A.K) :=
  {ξ | (∃ r, s < r ∧ IsStratumGenericPoint A φ ξ r) ∧ ξ ∉ D}

theorem remainingStrata_finite (hF : StrataFiniteness k) (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (s : ℕ)
    (D : Set (Subalgebra k A.K)) (hP : IsBoundaryComponentIdeals A φ E) : (remainingStrata A φ s D).Finite :=
  (hF A φ hP.phi (isSimpleNormalCrossingsAt_of_isBoundaryComponentIdeals A hP)).2.1.subset (fun _ ⟨⟨r, _, h⟩, _⟩ => ⟨r, h⟩)

theorem sncAboveRank_of_remainingStrata_eq_empty (hO : StableUnderIdealOps k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (A : LocalizedFrame k)
    (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K))
    (hinv : SncStrataInvariant A φ E m s D) (h0 : remainingStrata A φ s D = ∅) : SncAboveRank A φ s := by
  have hv := hN.var A.F.var A.F.idl
  have heq : normalizedBlowup A.space A.F.π = A.space := hV.eq_of_over hv.1 A.F.var hv.2.1.1
    (fun R hR => ⟨R, (hN.of_princ A.F.var A.F.idl hR).2 (A.pp R hR), dominates_refl R⟩)
  refine ⟨A.F.π, (hO A.K A.j A.F A.c).1, fun R hR _ => by rw [heq]; exact hR, ?_⟩
  intro ξ r hsr hξ R hR hle
  rw [heq] at hR
  have hD : ξ ∈ D := by
    by_contra hn
    have h : ξ ∈ remainingStrata A φ s D := ⟨⟨r, hsr, hξ⟩, hn⟩
    rw [h0] at h; exact h
  exact (isSimpleNormalCrossingsAt_congr (hI.pull_self A.F.var A.F.idl hR)).2 ((hinv.2.2.2.2 ξ hD).2 R hR hle)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem sncAboveRank_of_sncStrataInvariant (hS : ExistsStableIdealSncAlongInsertedStratum k) (hF : StrataFiniteness k) (hK : LocalizationPreservesProperties k) (hM : ModelIsBlowupOfFrame k) (hO : StableUnderIdealOps k)
    (hE : ExistsLocalization k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) :
    ∀ n (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (N : ℕ) (E : Fin N → IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K)),
      SncStrataInvariant A φ E m s D → (remainingStrata A φ s D).ncard = n → SncAboveRank A φ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A φ N E m s D hinv hn
  obtain ⟨hSet, hcod, hsm, hDf, hD⟩ := hinv
  have hUf := remainingStrata_finite hF A φ E s D hSet.1
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact sncAboveRank_of_remainingStrata_eq_empty hO hN hV hI A φ E m s D ⟨hSet, hcod, hsm, hDf, hD⟩ ((Set.ncard_eq_zero hUf).1 hn)
  classical
  let f : Subalgebra k A.K → ℕ := fun ξ => if h : ∃ r, IsStratumGenericPoint A φ ξ r then Classical.choose h else 0
  have huniq := (hF A φ hSet.1.phi (isSimpleNormalCrossingsAt_of_isBoundaryComponentIdeals A hSet.1)).2.2.1
  let Rk : Set ℕ := {r | ∃ ξ, s < r ∧ IsStratumGenericPoint A φ ξ r ∧ ξ ∉ D}
  have hRkf : Rk.Finite := (hUf.image f).subset (by
    rintro r ⟨ξ, hsr, hξ, hn'⟩
    refine ⟨ξ, ⟨⟨r, hsr, hξ⟩, hn'⟩, ?_⟩
    have h : ∃ r, IsStratumGenericPoint A φ ξ r := ⟨r, hξ⟩
    simp only [f, dif_pos h]
    exact huniq ξ _ _ (Classical.choose_spec h) hξ)
  have hUne : (remainingStrata A φ s D).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨ξ0, ⟨r0, hsr0, hξ0⟩, hn0⟩ := hUne
  obtain ⟨r, ⟨ξ, hsr, hξ, hξD⟩, hmax⟩ := Set.exists_max_image Rk id hRkf ⟨r0, ξ0, hsr0, hξ0, hn0⟩
  have hup : ∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ξ' ∈ D := by
    intro ξ' r' hr hst
    by_contra hn'
    have h := hmax r' ⟨ξ', by omega, hst, hn'⟩
    simp only [id] at h
    omega
  obtain ⟨I, hIst, hiso, hSnc⟩ := hS A φ N E D ξ r m s hSet hcod hsm hξ hsr hDf
    (fun ξ' h => ⟨by obtain ⟨⟨r', h1, h2⟩, -⟩ := hD ξ' h; exact ⟨r', by omega, h2⟩, (hD ξ' h).2⟩) hup
  obtain ⟨F', c', pp, hX, hL⟩ := exists_localization_normalizedBlowup_of_isStable hE hN hV A I hIst
  have hk := hK A I F' c' pp hL
  obtain ⟨hpre', -, hstr⟩ := hk.2.2.2.2.2.2 N E φ hSet.1 hiso
  have hinF : ∀ ξ' r', IsStratumGenericPoint A φ ξ' r' → ξ' ∈ F'.X := fun ξ' r' h => by
    rw [hX]; exact hiso ξ' h.1 h.2.1
  have hU' : remainingStrata (withFrame A F' c' pp) (pullback A.space φ) s (insert ξ D) = remainingStrata A φ s D \ {ξ} := by
    ext ξ'
    constructor
    · rintro ⟨⟨r', h1, h2⟩, h3⟩
      exact ⟨⟨⟨r', h1, ((hstr ξ' r').1 h2).2⟩, fun h => h3 (Or.inr h)⟩, fun h => h3 (Or.inl h)⟩
    · rintro ⟨⟨⟨r', h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨r', h1, (hstr ξ' r').2 ⟨hinF ξ' r' h2, h2⟩⟩, ?_⟩
      rintro (h | h)
      exacts [h4 h, h3 h]
  have hξU : ξ ∈ remainingStrata A φ s D := ⟨⟨r, hsr, hξ⟩, hξD⟩
  have hlt : (remainingStrata (withFrame A F' c' pp) (pullback A.space φ) s (insert ξ D)).ncard < n := by
    rw [hU', Set.ncard_sdiff_singleton_of_mem hξU]; omega
  refine sncAboveRank_of_sncAboveRank_withFrame hK hM A φ I E s hSet.1 hiso F' c' pp hL hX
    (ih _ hlt (withFrame A F' c' pp) (pullback A.space φ) N (fun l => pullback A.space (E l)) m s (insert ξ D) ?_ rfl)
  refine ⟨⟨hpre', fun R hR => ⟨(hk.2.2.1 φ ⟨hSet.1.phi, fun R hR => (hSet.2 R hR).1⟩).2 R hR,
    fun l => (hk.2.2.1 (E l) ⟨hSet.1.st l, fun R hR => (hSet.2 R hR).2 l⟩).2 R hR⟩⟩,
    (hk.1 m s hcod hsm).1, (hk.1 m s hcod hsm).2, hDf.insert ξ, ?_⟩
  intro ξ' hmem
  have hst : ∃ r', s < r' ∧ IsStratumGenericPoint A φ ξ' r' := by
    rcases hmem with h | h
    · rw [h]; exact ⟨r, hsr, hξ⟩
    · exact (hD ξ' h).1
  obtain ⟨r', h1, h2⟩ := hst
  refine ⟨⟨r', h1, (hstr ξ' r').2 ⟨hinF ξ' r' h2, h2⟩⟩, fun R hR hle => ?_⟩
  have hR' : R ∈ normalizedBlowup A.space I := by rw [← hX]; exact hR
  exact (isSimpleNormalCrossingsAt_congr (hk.2.2.2.1 R hR)).2 (hSnc ξ' hmem R hR' hle)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataInduction
universe u

theorem existsStableIdealSncAboveRank_of_insertedStratum {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hS : ExistsStableIdealSncAlongInsertedStratum k) (hF : StrataFiniteness k)
    (hK : LocalizationPreservesProperties k) (hM : ModelIsBlowupOfFrame k) (hO : StableUnderIdealOps k) (hE : ExistsLocalization k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) : ExistsStableIdealSncAboveRank k := by
  intro A φ m s hφ hsnc hcod hsm
  obtain ⟨⟨N, E, hP⟩, -⟩ := hF A φ hφ hsnc
  have hmem : ∀ J ∈ φ :: List.ofFn E, J = φ ∨ ∃ l, J = E l := by
    intro J hJ
    rcases List.mem_cons.1 hJ with h | h
    · exact Or.inl h
    · obtain ⟨l, hl⟩ := List.mem_ofFn.1 h
      exact Or.inr ⟨l, hl.symm⟩
  have hst : ∀ J ∈ φ :: List.ofFn E, A.IsStable J := by
    intro J hJ
    rcases hmem J hJ with h | ⟨l, h⟩
    · rw [h]; exact hφ
    · rw [h]; exact hP.st l
  have hI0 : A.IsStable ((List.ofFn E).foldr mulIdeal φ) := StrataInduction.isStable_foldr_mulIdeal hO A hst
  have hiso0 : IsIsoOffLocus A φ ((List.ofFn E).foldr mulIdeal φ) := by
    intro R hR h1
    refine (hN.of_princ A.F.var hI0.1.1 hR).2 (isPrincipalAt_foldr_mulIdeal ?_)
    intro J hJ
    have hat := hI.at_pt (StrataInduction.isOpenIn_self hV A.F.var) (hst J hJ).1.1 hR
    rcases hmem J hJ with h | ⟨l, h⟩
    · rw [h] at hat ⊢; exact ⟨1, eq_spanIn_one_of_one_mem hat.1 hat.2.1 h1⟩
    · rw [h] at hat ⊢
      obtain ⟨C, α, -, hα, hout⟩ := hP.loc R hR h1
      by_cases hl : l ∈ Set.range α
      · obtain ⟨i, rfl⟩ := hl; exact ⟨_, hα i⟩
      · exact ⟨1, eq_spanIn_one_of_one_mem hat.1 hat.2.1 (hout l hl)⟩
  obtain ⟨F', c', pp, hX, hL⟩ := exists_localization_normalizedBlowup_of_isStable hE hN hV A _ hI0
  have hk := hK A _ F' c' pp hL
  have hpre := (hk.2.2.2.2.2.2 N E φ hP hiso0).1
  have hpr : ∀ R ∈ F'.X, ∀ J ∈ φ :: List.ofFn E, IsPrincipalAt (pullback A.space J) R := by
    intro R hR
    rw [hX] at hR
    have hv := hN.var A.F.var hI0.1.1
    obtain ⟨g, hg⟩ := hv.2.2.1 R hR
    have hloc : BirationalSubalgebras.IsLocalSubalgebra R := by
      obtain ⟨B, -, hB2, -⟩ := hV.pt hv.1 hR
      exact (hB.spec_iff.1 hB2).1
    obtain ⟨R0, hR0, j, hj, hj0, -, -, -, hdom⟩ := hR
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hj' : j ∈ pullback A.space ((List.ofFn E).foldr mulIdeal φ) R := Submodule.subset_span ⟨R0, hR0, hdom, hj⟩
      rw [hg] at hj'
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hj'
      exact hj0 (by rw [← ht, smul_zero])
    exact isPrincipalAt_pullback_of_foldr_mulIdeal hB hI A.F.var hloc ⟨R0, hR0, hdom⟩ g hg0 hg
  have hinv : SncStrataInvariant (withFrame A F' c' pp) (pullback A.space φ) (fun l => pullback A.space (E l)) m s ∅ :=
    ⟨⟨hpre, fun R hR => ⟨hpr R hR φ List.mem_cons_self,
      fun l => hpr R hR (E l) (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨l, rfl⟩))⟩⟩,
      (hk.1 m s hcod hsm).1, (hk.1 m s hcod hsm).2, Set.finite_empty, fun _ h => h.elim⟩
  exact sncAboveRank_of_sncAboveRank_withFrame hK hM A φ _ E s hP hiso0 F' c' pp hL hX
    (sncAboveRank_of_sncStrataInvariant hS hF hK hM hO hE hN hV hI _ (withFrame A F' c' pp) (pullback A.space φ) N (fun l => pullback A.space (E l)) m s ∅ hinv rfl)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end SncAboveRankInduction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

universe u

theorem existsStableIdealSncAboveRank_of_hasRelativeResolution (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hAll : ∀ B : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame k, B.HasRelativeResolution) :
    ExistsStableIdealSncAboveRank k := by
  have hL : StratumResolutionOfCodimZero k :=
    stratumResolutionOfCodimZero_of_hasRelativeResolution
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.idealSheafProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.integralClosureProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalizedBlowupUniversalProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stableUnderIdealOps k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.existsRestrictionToClosure k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.restrictionIsResolvableOfCoherent k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stableIdealsRestrict k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.sncModelOfResolvable k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.restrictionLogRegularNearNbhd k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.sncOnFiniteChartCover k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.strictlyStableIdealProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.transverseCutProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.monomialIdealProperties k _ _)
      hAll
  have hS : ExistsStableIdealSncAlongInsertedStratum k :=
    existsStableIdealSncAlongInsertedStratum
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.idealSheafProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalizedBlowupProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalizedBlowupUniversalProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.integralClosureProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.gradedSubalgebraProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stableUnderIdealOps k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.strictlyStableIdealProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.existsLocalization k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.localizationProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.localizationPreservesProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.modelIsBlowupOfFrame k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.extendFromInvariantOpenIsStable k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.monomialIdealProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.logResolutionOfLogRegularLocus k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.sncWhereRadiusIsUnitPreserved k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stratumClosureProperties k _ _)
      hL
  exact existsStableIdealSncAboveRank_of_insertedStratum hS
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.strataFiniteness k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.localizationPreservesProperties k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.modelIsBlowupOfFrame k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stableUnderIdealOps k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.existsLocalization k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.idealSheafProperties k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalizedBlowupProperties k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k _ _)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
