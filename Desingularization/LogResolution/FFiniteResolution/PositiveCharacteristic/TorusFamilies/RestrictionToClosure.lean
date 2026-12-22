module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InducedReparametrizations
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RenameVariables
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalMonomialScaling

@[expose] public section

section LogSubmersiveLists

section ResidueImagePresentations

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

lemma dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

lemma isPoint_of_mem (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, _⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalSubalgebra R := (hB.pt (isPoint_of_mem hV hW hR)).1

lemma isNormal_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsNormal R := (hB.pt (isPoint_of_mem hV hW hR)).2.1

lemma le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := (hB.spec_iff.1 h).2.1

lemma isConstantCoeffSection_expansion (p : LocalPresentation k K) : IsConstantCoeffSection p.τ := p.id0

lemma mem_residueImage {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {R : Subalgebra k K} {x : K'} :
    x ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  simp [residueImage, Subalgebra.mem_map, Subalgebra.mem_comap]

lemma residueImage_le_normalization {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (R : Subalgebra k K) :
    residueImage ρ R ≤ GlobalPresentations.normalization (residueImage ρ R) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral (residueImage ρ R) x
  exact isIntegral_algebraMap (R := residueImage ρ R) (A := K') (x := ⟨x, hx⟩)

lemma residueImage_eq_map {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {O : Subalgebra k K} (h : O ≤ ξ) :
    residueImage ρ O = (⊤ : Subalgebra k O).map (ρ.comp (Subalgebra.inclusion h)) := by
  ext x
  rw [mem_residueImage, Subalgebra.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, trivial, by simp⟩
  · rintro ⟨a, -, rfl⟩
    exact ⟨Subalgebra.inclusion h a, a.2, rfl⟩

lemma residueImage_fg {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {O : Subalgebra k K} (h : O ≤ ξ) (hO : O.FG) :
    (residueImage ρ O).FG := by
  rw [residueImage_eq_map ρ h]
  exact Subalgebra.FG.map _ ((Subalgebra.fg_top O).2 hO)

lemma isFractionSubalgebra_residueImage (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {O : Subalgebra k K}
    (hξ : ξ ∈ spec O) : IsFractionSubalgebra (residueImage ρ O) := by
  intro x
  obtain ⟨f, rfl⟩ := hρ.1 x
  obtain ⟨hOξ, hloc⟩ := (hB.spec_iff.1 hξ).2
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hloc f f.2
  have hbne : ρ ⟨b, hOξ hb⟩ ≠ 0 := fun h => (hρ.2 _).1 h hbu
  refine ⟨ρ ⟨a, hOξ ha⟩, mem_residueImage.2 ⟨_, ha, rfl⟩, ρ ⟨b, hOξ hb⟩, mem_residueImage.2 ⟨_, hb, rfl⟩, hbne, ?_⟩
  rw [eq_div_iff hbne, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [hfab, div_mul_cancel₀ _ hbu.2.1]

lemma adjoin_range_comp_inclusion_eq_top (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {O : Subalgebra k K}
    (h : O ≤ ξ) (hξ : ξ ∈ spec O) :
    IntermediateField.adjoin k (Set.range (ρ.comp (Subalgebra.inclusion h)) ∪
      Set.range (Empty.elim : Empty → K')) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, _, rfl⟩ := isFractionSubalgebra_residueImage hB hρ hξ x
  have h1 : ∀ y ∈ residueImage ρ O, y ∈ IntermediateField.adjoin k (Set.range (ρ.comp (Subalgebra.inclusion h)) ∪
      Set.range (Empty.elim : Empty → K')) := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hy
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨f, hf⟩, rfl⟩)
  exact div_mem (h1 a ha) (h1 b hb)

lemma preserves_expansion_and_radius_mem_of_chartAlgebra_le (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {ξ : Subalgebra k K}
    (hξ : ξ ∈ X) (m : PresentationFamily X) (i : m.ι) (hi : m.A i ≤ ξ) :
    Preserves (m.p i).τ ξ ∧ (m.p i).T ∈ ξ ∧ ξ ∈ spec (m.A i) := by
  have hsp : ξ ∈ spec (m.A i) := hV.chart_mem hX (m.chart i).2.1 hξ hi
  have hk := hK.kalg (m.chart i).2.2.1
  exact ⟨hK.kloc (m.p i).τ (isConstantCoeffSection_expansion _) hk.1 (hB.spec_iff.1 hsp).2, hi hk.2, hsp⟩

lemma closureIdeal_self (ξ : Subalgebra k K) : closureIdeal ξ ξ = nonUnitsIn ξ := by
  ext f
  simp only [closureIdeal, nonUnitsIn, Set.mem_setOf_eq]
  exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩

lemma presentation_mem_presentationsAt_of_mem_spec {X : BirationalSpace k K} (m : PresentationFamily X) (i : m.ι) {R : Subalgebra k K} (h : R ∈ spec (m.A i)) :
    m.p i ∈ m.presentationsAt R := ⟨i, rfl, R, h, dominates_refl R⟩

lemma exists_eq_presentation_of_mem_presentationsAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (m : PresentationFamily X) {R : Subalgebra k K}
    (hR : R ∈ X) {p : LocalPresentation k K} (hp : p ∈ m.presentationsAt R) : ∃ i, p = m.p i ∧ R ∈ spec (m.A i) := by
  obtain ⟨i, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨i, rfl, hV.chart_mem hX (m.chart i).2.1 hR ((le_of_mem_spec hB hR₀).trans hd.1)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies

end ResidueImagePresentations

section RestrictedPresentation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : BirationalSpace k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

noncomputable def restrictPres (m : PresentationFamily X) (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p')
    (i : {i : m.ι // m.A i ≤ ξ}) : LocalPresentation k K' := (hex i).choose

lemma inducesPresentation_restrictPres (m : PresentationFamily X) (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p')
    (i : {i : m.ι // m.A i ≤ ξ}) : InducesPresentation ξ ρ (m.p i.1) (restrictPres m hex i) :=
  (hex i).choose_spec

lemma preserves_restrictPres_normalization (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (i : {i : m.ι // m.A i ≤ ξ}) :
    Preserves (restrictPres m hex i).τ (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨hsp, -, -, -⟩ := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  have hk := hK.kalg (m.chart i.1).2.2.1
  have hres := hI.res ξ ρ (m.p i.1) (restrictPres m hex i) (m.A i.1) i.2 (inducesPresentation_restrictPres m hex i) hk.1 hk.2
  exact hK.mapsCoeffsInto_normalization (restrictPres m hex i).τ (isConstantCoeffSection_expansion _) (residueImage_fg ρ i.2 (m.chart i.1).1.1)
    (isFractionSubalgebra_residueImage hB hρ hsp) (fun f hf d => residueImage_le_normalization ρ _ (hres.2 f hf d))

lemma isAffineChart_normalization_residueImage (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (i : {i : m.ι // m.A i ≤ ξ}) :
    GlobalPresentations.IsAffineChart (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) ∧ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) ⊆ restrictSpace X ρ ∧
    (restrictPres m hex i).IsAdaptedToChart (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) ∧ (restrictPres m hex i).IsGroupLaw := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨hsp, hch, hiff, -⟩ := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  have hk := hK.kalg (m.chart i.1).2.2.1
  have hres := hI.res ξ ρ (m.p i.1) (restrictPres m hex i) (m.A i.1) i.2 (inducesPresentation_restrictPres m hex i) hk.1 hk.2
  have hkeep := preserves_restrictPres_normalization hB hK hI hRB hX hξ hρ m hex i
  refine ⟨hch, fun R' hR' => ((hiff R').1 hR').1, ?_,
    hI.grp ξ ρ _ _ hρ.1 (inducesPresentation_restrictPres m hex i) (m.chart i.1).2.2.2⟩
  exact hAlg (m.A i.1) (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) (ρ.comp (Subalgebra.inclusion i.2)) (m.p i.1)
    (restrictPres m hex i) (Empty.elim : Empty → K') (m.chart i.1).2.2.1 hch
    (fun a => residueImage_le_normalization ρ _ (mem_residueImage.2 ⟨Subalgebra.inclusion i.2 a, a.2, rfl⟩)) hres.1
    (fun a => a.elim) (adjoin_range_comp_inclusion_eq_top hB hρ i.2 hsp) hkeep

lemma exists_mem_spec_normalization_residueImage (hB : SubalgebraSpecProperties k) (hRB : ClosureNormalizationProperties k) (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ)
    (m : PresentationFamily X) :
    ∀ R' ∈ restrictSpace X ρ, ∃ i : {i : m.ι // m.A i ≤ ξ}, R' ∈ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  intro R' hR'
  obtain ⟨R, hBel, -⟩ := id hR'
  obtain ⟨i, hi⟩ := m.cover R hBel.1
  have hle : m.A i ≤ ξ := (le_of_mem_spec hB hi).trans hBel.2.1
  exact ⟨⟨i, hle⟩, ((h4 (m.A i) (m.chart i).1 (m.chart i).2.1 hle).2.2.1 R').2 ⟨hR', R, hi, hBel⟩⟩

lemma exists_isReparametrization_restrictPres (hB : SubalgebraSpecProperties k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X)
    (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X) (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') :
    ∀ i l : {i : m.ι // m.A i ≤ ξ}, ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) ∩
      spec (GlobalPresentations.normalization (residueImage ρ (m.A l.1))), (restrictPres m hex i).T = (restrictPres m hex l).T ∧
      ∃ c, IsReparametrization R' c ∧ ∀ f, (restrictPres m hex l).τ f = subst c ((restrictPres m hex i).τ f) := by
  obtain ⟨-, huniq, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  rintro i l R' ⟨h1, h2⟩
  have hc1 := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  have hc2 := h4 (m.A l.1) (m.chart l.1).1 (m.chart l.1).2.1 l.2
  obtain ⟨-, R1, hR1, hB1⟩ := (hc1.2.2.1 R').1 h1
  obtain ⟨-, R2, hR2, hB2⟩ := (hc2.2.2.1 R').1 h2
  have hloc : IsLocalSubalgebra R' := (hB.pt ⟨_, hc1.2.1, h1⟩).1
  obtain rfl := huniq R' R1 R2 hloc hB1 hB2
  obtain ⟨hT, c, hc, hf⟩ := m.compat i.1 l.1 R1 ⟨hR1, hR2⟩
  refine ⟨?_, (hI.rep ξ ρ (m.p i.1) (restrictPres m hex i) (m.p l.1) (restrictPres m hex l) R1 R' hρ.1 hB1.2.1 hB1.2.2.1
    (inducesPresentation_restrictPres m hex i) (inducesPresentation_restrictPres m hex l)).1 ⟨c, hc, hf⟩⟩
  obtain ⟨-, -, ⟨hT1, e1⟩, -⟩ := inducesPresentation_restrictPres m hex i
  obtain ⟨-, -, ⟨hT2, e2⟩, -⟩ := inducesPresentation_restrictPres m hex l
  rw [e1, e2]
  congr 1
  exact Subtype.ext hT

noncomputable def restrictFamily (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (V' : BirationalSpace k K') (hV' : V' = restrictSpace X ρ) :
    PresentationFamily V' where
  ι := {i : m.ι // m.A i ≤ ξ}
  fin := by have := m.fin; infer_instance
  A i := GlobalPresentations.normalization (residueImage ρ (m.A i.1))
  p := restrictPres m hex
  chart i := by rw [hV']; exact isAffineChart_normalization_residueImage hB hK hAlg hI hRB hX hξ hρ m hex i
  cover := by rw [hV']; exact exists_mem_spec_normalization_residueImage hB hRB hX hξ hρ m
  compat := exists_isReparametrization_restrictPres hB hI hRB hX hξ hρ m hex

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies

end RestrictedPresentation

section RestrictedFamilyCorrespondence

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : BirationalSpace k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

lemma exists_eq_restrictPres_of_mem_restrictFamily (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (V' : BirationalSpace k K') (hV' : V' = restrictSpace X ρ)
    {R' : Subalgebra k K'} (hR' : R' ∈ restrictSpace X ρ) {R : Subalgebra k K} (hBel : LiesOverInClosure X ρ R' R) {p' : LocalPresentation k K'}
    (hp' : p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R') :
    ∃ i : {i : m.ι // m.A i ≤ ξ}, p' = restrictPres m hex i ∧ R ∈ spec (m.A i.1) ∧
      R' ∈ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨hvar, huniq, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨i, rfl, R₀', hR₀', hd⟩ := hp'
  have hc := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  obtain ⟨-, R1, hR1, hB1⟩ := (hc.2.2.1 R₀').1 hR₀'
  have hloc : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem hB hV hvar hR'
  have hB1' : LiesOverInClosure X ρ R' R1 := ⟨hB1.1, hB1.2.1, dominates_trans hd hB1.2.2⟩
  obtain rfl := huniq R' R1 R hloc hB1' hBel
  exact ⟨i, rfl, hR1, (hc.2.2.1 R').2 ⟨hR', R1, hR1, hBel⟩⟩

lemma exists_mem_restrictFamily_inducesPresentation (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (V' : BirationalSpace k K') (hV' : V' = restrictSpace X ρ)
    {R' : Subalgebra k K'} (hR' : R' ∈ restrictSpace X ρ) {R : Subalgebra k K} (hBel : LiesOverInClosure X ρ R' R) {p : LocalPresentation k K}
    (hp : p ∈ m.presentationsAt R) :
    ∃ p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R', InducesPresentation ξ ρ p p' := by
  obtain ⟨i, rfl, hRi⟩ := exists_eq_presentation_of_mem_presentationsAt hB hV hX m hBel.1 hp
  have hle : m.A i ≤ ξ := (le_of_mem_spec hB hRi).trans hBel.2.1
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  have hc := h4 (m.A i) (m.chart i).1 (m.chart i).2.1 hle
  exact ⟨restrictPres m hex ⟨i, hle⟩, ⟨⟨i, hle⟩, rfl, R', (hc.2.2.1 R').2 ⟨hR', R, hRi, hBel⟩, dominates_refl R'⟩,
    inducesPresentation_restrictPres m hex ⟨i, hle⟩⟩

lemma restrictFamily_presentationsAt_correspond (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (V' : BirationalSpace k K') (hV' : V' = restrictSpace X ρ) :
    ∀ R' ∈ V', ∀ R, LiesOverInClosure X ρ R' R →
      (∀ p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R', ∃ p ∈ m.presentationsAt R, InducesPresentation ξ ρ p p') ∧
      ∀ p ∈ m.presentationsAt R, ∃ p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R', InducesPresentation ξ ρ p p' := by
  intro R' hR' R hBel
  have hR'' : R' ∈ restrictSpace X ρ := hV' ▸ hR'
  refine ⟨fun p' hp' => ?_, fun p hp => exists_mem_restrictFamily_inducesPresentation hB hK hAlg hI hRB hV hX hξ hρ m hex V' hV' hR'' hBel hp⟩
  obtain ⟨i, rfl, hRi, -⟩ := exists_eq_restrictPres_of_mem_restrictFamily hB hK hAlg hI hRB hV hX hξ hρ m hex V' hV' hR'' hBel hp'
  exact ⟨m.p i.1, presentation_mem_presentationsAt_of_mem_spec m i.1 hRi, inducesPresentation_restrictPres m hex i⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies

end RestrictedFamilyCorrespondence

section RestrictedFamilyStable

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : BirationalSpace k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

lemma monomials_congr {π₁ π₂ : IdealSheaf k K} {R : Subalgebra k K} (h : π₁ R = π₂ R) : monomials π₁ R = monomials π₂ R := by
  simp [monomials, h]

lemma restrictFamily_stable (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hIc : IntegralClosureProperties k) (hId : IdealSheafProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') {j : ℕ} (F' : TorusVarietyWithBoundary k K' j)
    (hX' : F'.X = restrictSpace X ρ) (φ : IdealSheaf k K) (hπ' : F'.π = restrictIdeal X ρ φ) (hst : m.StabilizesIdeal X φ)
    (hpr : ∀ R ∈ X, IsPrincipalAt φ R) :
    (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX').StabilizesIdeal F'.X (pullback F'.X F'.π) := by
  obtain ⟨hvar, -, -, -, h5, -⟩ := hRB X ξ ρ hX hξ hρ
  intro R' hR' p' hp' f hf
  rw [hId.pull_self F'.var F'.idl hR'] at hf ⊢
  have hR'' : R' ∈ restrictSpace X ρ := hX' ▸ hR'
  obtain ⟨R, hBel, -⟩ := id hR''
  obtain ⟨i, rfl, hRi, hR'i⟩ := exists_eq_restrictPres_of_mem_restrictFamily hB hK hAlg hI hRB hV hX hξ hρ m hex F'.X hX' hR'' hBel hp'
  have hloc : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem hB hV hvar hR''
  have h5' : F'.π R' = spanIn R' (residueImageSet ρ (φ R)) := by rw [hπ']; exact h5 φ R' R hloc hBel
  rw [h5'] at hf ⊢
  have hkR' : Preserves (restrictPres m hex i).τ R' :=
    hK.kloc _ (isConstantCoeffSection_expansion _) (preserves_restrictPres_normalization hB hK hI hRB hX hξ hρ m hex i) (hB.spec_iff.1 hR'i).2
  have hgen : ∀ g ∈ residueImageSet ρ (φ R), HasCoeffsIn (spanIn R' (residueImageSet ρ (φ R))) ((restrictPres m hex i).τ g) := by
    rintro g ⟨f, hfφ, rfl⟩
    have h1 : HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (φ R)) ((m.p i.1).τ f) :=
      hst R hBel.1 (m.p i.1) (presentation_mem_presentationsAt_of_mem_spec m i.1 hRi) f hfφ
    obtain ⟨g0, hg0⟩ := hpr R hBel.1
    have hicl : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (φ R) = φ R := by
      rw [hg0, (hIc.span (R := R) (I := {g0})).2.1, hIc.princ (isNormal_of_mem hB hV hX hBel.1)]
    rw [hicl] at h1
    intro d
    exact Submodule.subset_span (hI.coef ξ ρ (m.p i.1) (restrictPres m hex i) (φ R) f (inducesPresentation_restrictPres m hex i) h1 d)
  have h2 := hK.kspan _ hkR' hgen f hf
  intro d
  exact (hIc.span (R := R') (I := spanIn R' (residueImageSet ρ (φ R)))).2.2.1 (Submodule.subset_span (h2 d))

lemma restrictFamily_radius_mem_monomials (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hId : IdealSheafProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') {j : ℕ} (F' : TorusVarietyWithBoundary k K' j)
    (hX' : F'.X = restrictSpace X ρ) (φ π : IdealSheaf k K) (hπ' : F'.π = restrictIdeal X ρ φ)
    (hpull : ∀ R ∈ X, pullback X π R = π R)
    (hmono : ∀ R' ∈ restrictSpace X ρ, ∀ R, LiesOverInClosure X ρ R' R → ∀ a : ξ, (a : K) ∈ monomials π R → ρ a ≠ 0 →
      ρ a ∈ monomials (restrictIdeal X ρ φ) R')
    (hrad : ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ spec (m.A i), (m.p i).T ∈ monomials (pullback X π) R) :
    ∀ i, ((restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX').p i).T = 0 ∨
      ∀ R' ∈ spec ((restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX').A i),
        ((restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX').p i).T ∈ monomials (pullback F'.X F'.π) R' := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  intro i
  have hc := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  obtain ⟨-, -, ⟨hT, e⟩, -⟩ := inducesPresentation_restrictPres m hex i
  show (restrictPres m hex i).T = 0 ∨ ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))),
    (restrictPres m hex i).T ∈ monomials (pullback F'.X F'.π) R'
  rw [e]
  by_cases h0 : ρ ⟨_, hT⟩ = 0
  · exact Or.inl h0
  rcases hrad i.1 with h | h
  · left
    have : (⟨(m.p i.1).T, hT⟩ : ξ) = 0 := Subtype.ext h
    rw [this, map_zero]
  right
  intro R' hR'
  obtain ⟨hR'', R, hRi, hBel⟩ := (hc.2.2.1 R').1 hR'
  have hMemVar : R' ∈ F'.X := hX' ▸ hR''
  rw [monomials_congr (hId.pull_self F'.var F'.idl hMemVar), hπ']
  refine hmono R' hR'' R hBel ⟨_, hT⟩ ?_ h0
  rw [← monomials_congr (hpull R hBel.1)]
  exact h R hRi

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies

end RestrictedFamilyStable

section LogSubmersiveLists

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

lemma exists_forall₂_of_forall_exists {α β : Type*} {R : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, R a b) → ∃ l' : List β, List.Forall₂ R l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_forall₂_of_forall_exists l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

lemma exists_mem_of_forall₂_of_mem {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

lemma pairwise_of_forall₂ {α β : Type*} {R : α → β → Prop} {P : α → α → Prop} {P' : β → β → Prop}
    {l : List α} {l' : List β} (h : List.Forall₂ R l l') (hp : l.Pairwise P)
    (himp : ∀ a b a' b', R a a' → R b b' → P a b → P' a' b') : l'.Pairwise P' := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hab hl ih =>
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun b' hb' => ?_, ih hp.2⟩
    obtain ⟨b, hb, hbb⟩ := exists_mem_of_forall₂_of_mem hl hb'
    exact himp _ _ _ _ hab hbb (hp.1 b hb)

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma logSubmersive_congr {π₁ π₂ : IdealSheaf k K} {R : Subalgebra k K} {s : SeriesExpansion K} (h : π₁ R = π₂ R)
    (hs : IsLogSubmersive π₁ R s) : IsLogSubmersive π₂ R s := by
  unfold IsLogSubmersive at *
  rw [← h]
  exact hs

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies

end LogSubmersiveLists

end LogSubmersiveLists

section RestrictionAbsorption

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedSeriesMaps
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem rename_subst {σ σ' ν ν' : Type} [Finite σ] (e : σ' ≃ σ) (E : ν' ≃ ν)
    (φ : σ → MvPowerSeries ν K) (hφ : ∀ i, constantCoeff (φ i) = 0) (F : MvPowerSeries σ K) :
    rename E.symm (subst φ F) = subst (fun j => rename E.symm (φ (e j))) (rename e.symm F) := by
  have : Finite σ' := Finite.of_equiv σ e.symm
  have hφs : HasSubst φ := hasSubst_of_constantCoeff_zero hφ
  have hψ : HasSubst (fun j => rename (R := K) E.symm (φ (e j))) :=
    hasSubst_of_constantCoeff_zero (fun j => by rw [constantCoeff_rename]; exact hφ _)
  rw [rename_eq_subst E.symm (subst φ F), rename_eq_subst e.symm F,
    subst_comp_subst_apply hφs (HasSubst.X_comp _), subst_comp_subst_apply (HasSubst.X_comp _) hψ]
  congr 1
  funext s
  simp only [Function.comp_apply]
  rw [subst_X hψ, Equiv.apply_symm_apply, rename_eq_subst]

theorem fst_sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr {σ₁ σ₁' σ₂ σ₂' : Type} (a : σ₁' ≃ σ₁) (b : σ₂' ≃ σ₂) (d : σ₁' ⊕ σ₂' →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumCongr a b) d)).1 =
      Finsupp.equivMapDomain a (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
  ext i
  simp [Finsupp.sumFinsuppEquivProdFinsupp, Finsupp.equivMapDomain_apply]

theorem snd_sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr {σ₁ σ₁' σ₂ σ₂' : Type} (a : σ₁' ≃ σ₁) (b : σ₂' ≃ σ₂) (d : σ₁' ⊕ σ₂' →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumCongr a b) d)).2 =
      Finsupp.equivMapDomain b (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
  ext i
  simp [Finsupp.sumFinsuppEquivProdFinsupp, Finsupp.equivMapDomain_apply]

theorem rename_compExpansion {σ₁ σ₁' σ₂ σ₂' : Type} (a : σ₁' ≃ σ₁) (b : σ₂' ≃ σ₂) (τ₁ : K → MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (f : K) :
    rename (Equiv.sumCongr a b).symm (compExpansion τ₁ τ₂ f) =
      compExpansion (fun g => rename a.symm (τ₁ g)) (fun g => rename b.symm (τ₂ g)) f := by
  ext d
  rw [VariableRenaming.coeff_rename_equiv, Equiv.symm_symm]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = coeff _ (rename a.symm (τ₁ (coeff _ (rename b.symm (τ₂ f)))))
  rw [VariableRenaming.coeff_rename_equiv, VariableRenaming.coeff_rename_equiv, Equiv.symm_symm, Equiv.symm_symm,
    fst_sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr, snd_sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr]

theorem isInducedSeriesMap_congr {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {σ : Type} {τ τ₂ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : IsInducedSeriesMap ξ ρ τ τ') (he : ∀ f, τ₂ f = τ f) : IsInducedSeriesMap ξ ρ τ₂ τ' := by
  have : τ₂ = τ := funext he
  rw [this]; exact h

theorem isInducedSeriesMap_of_inducesPresentation {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {p : LocalPresentation k K} {p' : LocalPresentation k K'}
    (hp : InducesPresentation ξ ρ p p') : ∃ h : p'.N = p.N, IsInducedSeriesMap ξ ρ (fun f => rename (finCongr h).symm (p.τ f)) p'.τ := by
  obtain ⟨hN, -, -, hc⟩ := hp
  refine ⟨hN, fun f d => ?_⟩
  obtain ⟨hf, eq⟩ := hc f d
  have key : coeff d (rename (finCongr hN).symm (p.τ f)) =
      coeff (Finsupp.equivMapDomain (finCongr hN) d) (p.τ f) := by
    rw [VariableRenaming.coeff_rename_equiv, Equiv.symm_symm]
  refine ⟨key ▸ hf, ?_⟩
  rw [eq]
  exact congrArg ρ (Subtype.ext key.symm)

theorem exists_isInducedSeriesMap_wordExpansion {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {l : List (LocalPresentation k K)} {l' : List (LocalPresentation k K')}
    (h : List.Forall₂ (InducesPresentation ξ ρ) l l') : ∃ e : (wordExpansion l').σ ≃ (wordExpansion l).σ,
      IsInducedSeriesMap ξ ρ (fun f => rename e.symm ((wordExpansion l).τ f)) (wordExpansion l').τ := by
  induction h with
  | nil =>
    refine ⟨Equiv.refl _, isInducedSeriesMap_of_exists fun f => ⟨C f, ?_, ?_⟩⟩
    · show map _ (C f) = rename _ (C (f : K))
      rw [map_C, rename_C]; rfl
    · show map _ (C f) = C (ρ f)
      rw [map_C]; rfl
  | @cons p p' l l' hp _ ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨hN, hpS⟩ := isInducedSeriesMap_of_inducesPresentation hp
    refine ⟨Equiv.sumCongr (finCongr hN) e, ?_⟩
    exact isInducedSeriesMap_congr (hpS.compExpansion he) (fun f => rename_compExpansion (finCongr hN) e p.τ (wordExpansion l).τ f)

theorem exists_subst_primeSubfield_of_isInducedSeriesMap (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hs : Function.Surjective ρ)
    {σ σ' ν ν' : Type} [Finite σ] (e : σ' ≃ σ) (E : ν' ≃ ν)
    {τ : K → MvPowerSeries σ K} {τ' : K' → MvPowerSeries σ' K'} {D : K → MvPowerSeries ν K}
    {D' : K' → MvPowerSeries ν' K'}
    (hτ : IsInducedSeriesMap ξ ρ (fun f => rename e.symm (τ f)) τ') (hD : IsInducedSeriesMap ξ ρ (fun f => rename E.symm (D f)) D')
    (φ : σ → MvPowerSeries ν K)
    (hφ : ∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (φ i) ∧ constantCoeff (φ i) = 0)
    (hid : ∀ f, D f = subst φ (τ f)) :
    ∃ φ' : σ' → MvPowerSeries ν' K',
      (∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') (φ' i) ∧ constantCoeff (φ' i) = 0) ∧
      ∀ f, D' f = subst φ' (τ' f) := by
  have : Finite σ' := Finite.of_equiv σ e.symm
  have hcψ : ∀ j d, coeff d (rename E.symm (φ (e j))) = coeff (Finsupp.equivMapDomain E d) (φ (e j)) :=
    fun j d => by rw [VariableRenaming.coeff_rename_equiv, Equiv.symm_symm]
  have hψξ : ∀ j, HasCoeffsIn (ξ : Set K) (rename E.symm (φ (e j))) := fun j d => by
    rw [hcψ]
    exact GlobalPresentations.mem_of_mem_primeSubfield_bot ξ ((hφ (e j)).1 _)
  let ψξ : σ' → MvPowerSeries ν' ξ := fun j => liftCoeffs (hψξ j)
  have hψ0 : ∀ j, constantCoeff (ψξ j) = 0 := fun j =>
    constantCoeff_liftCoeffs_eq_zero _ (by rw [constantCoeff_rename]; exact (hφ (e j)).2)
  refine ⟨fun j => map ρ.toRingHom (ψξ j), fun j => ⟨fun d => ?_, ?_⟩, fun f' => ?_⟩
  · rw [coeff_map]
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 ((hφ (e j)).1 (Finsupp.equivMapDomain E d))
    have h1 : coeff d (ψξ j) = algebraMap k ξ a := Subtype.ext (by
      show coeff d (rename E.symm (φ (e j))) = algebraMap k K a
      rw [hcψ, ← ha]; rfl)
    rw [h1]
    show ρ (algebraMap k ξ a) ∈ ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K')
    rw [ρ.commutes]
    exact Subalgebra.algebraMap_mem (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') a
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hψ0, map_zero]
  · obtain ⟨f, rfl⟩ := hs f'
    rw [hD.apply_eq_map_liftCoeffs f, hτ.apply_eq_map_liftCoeffs f]
    have key : liftCoeffs (hD.hasCoeffsIn f) = subst ψξ (liftCoeffs (hτ.hasCoeffsIn f)) := map_val_injective ξ _ (by
      rw [map_subst_of_constantCoeff_eq_zero _ ψξ hψ0, map_liftCoeffs, map_liftCoeffs, hid, rename_subst e E φ (fun i => (hφ i).2)]
      congr 1)
    rw [key, map_subst_of_constantCoeff_eq_zero _ ψξ hψ0]

theorem absorbsBySubstitution_induced (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hs : Function.Surjective ρ)
    {L : List (LocalPresentation k K)} {L' : List (LocalPresentation k K')} {p : LocalPresentation k K} {p' : LocalPresentation k K'}
    (hL : List.Forall₂ (InducesPresentation ξ ρ) L L') (hp : InducesPresentation ξ ρ p p') (h : AbsorbsBySubstitution L p) : AbsorbsBySubstitution L' p' := by
  obtain ⟨e, he⟩ := exists_isInducedSeriesMap_wordExpansion hL
  obtain ⟨hN, hpS⟩ := isInducedSeriesMap_of_inducesPresentation hp
  have := (wordExpansion L).fin
  obtain ⟨⟨φ, hφ, hid⟩, ⟨φ', hφ', hid'⟩⟩ := h
  exact ⟨exists_subst_primeSubfield_of_isInducedSeriesMap ξ ρ hs e (Equiv.sumCongr e (finCongr hN)) he
      (isInducedSeriesMap_congr (he.compExpansion hpS) (fun f => rename_compExpansion e (finCongr hN) (wordExpansion L).τ p.τ f)) φ hφ hid,
    exists_subst_primeSubfield_of_isInducedSeriesMap ξ ρ hs e (Equiv.sumCongr (finCongr hN) e) he
      (isInducedSeriesMap_congr (hpS.compExpansion he) (fun f => rename_compExpansion (finCongr hN) e p.τ (wordExpansion L).τ f)) φ' hφ' hid'⟩

theorem forall₂_exists_mem_left {α β : Type*} {P : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ P l l') : ∀ b ∈ l', ∃ a ∈ l, P a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | @cons a b l l' hab _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨a, List.mem_cons_self .., hab⟩
    · obtain ⟨a', ha', h'⟩ := ih c hc
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem absorbsBySubstitution_of_isResidueMap (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hρ : IsResidueMap ξ ρ) (tor : LocalPresentation k K) (l : List (LocalPresentation k K))
    (tor' : LocalPresentation k K') (l' : List (LocalPresentation k K')) :
    List.Forall₂ (InducesPresentation ξ ρ) (tor :: l) (tor' :: l') → (∀ p ∈ tor :: l, AbsorbsBySubstitution (tor :: l) p) →
      ∀ p' ∈ tor' :: l', AbsorbsBySubstitution (tor' :: l') p' := by
  intro hL hA p' hp'
  obtain ⟨p, hp, hind⟩ := forall₂_exists_mem_left hL p' hp'
  exact absorbsBySubstitution_induced ξ ρ hρ.1 hL hind (hA p hp)

theorem exists_forall₂_forall₂_of_forall₂_forall₂ {α β γ δ : Type*} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → δ → Prop} {T : δ → γ → Prop}
    (H : ∀ a b c, P a b → Q b c → ∃ d, S a d ∧ T d c) :
    ∀ {A : List α} {B : List β} {L' : List γ}, List.Forall₂ P A B → List.Forall₂ Q B L' →
      ∃ L : List δ, List.Forall₂ S A L ∧ List.Forall₂ T L L' := by
  intro A B L' h1 h2
  induction h1 generalizing L' with
  | nil => cases h2; exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | cons hab _ ih =>
    cases h2 with
    | cons hbc hrest =>
      obtain ⟨d, hd1, hd2⟩ := H _ _ _ hab hbc
      obtain ⟨L, hL1, hL2⟩ := ih hrest
      exact ⟨d :: L, List.Forall₂.cons hd1 hL1, List.Forall₂.cons hd2 hL2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedSeriesMaps

end RestrictionAbsorption

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsRestrictionToClosure_of_restrictionPreservesUnit (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hK : PreservationProperties k)
    (hAlg : CarrierBaseChange k) (hT : TorusPresentationProperties k) (hI : InducedPresentationProperties k) (hRF : ExistsRestrictedFrame k) (hRU : RestrictionPreservesUnit k) (hRB : ClosureNormalizationProperties k) :
    GaussPointCharts.ExistsRestrictionToClosure k := by
  intro A ξ K' _ _ ρ φ r c hξ hρ hSS hPφ h1 hcut hU
  obtain ⟨F', hpp, hX', hπ', hpc⟩ := hRF A ξ K' ρ φ r c hξ hρ hSS hPφ h1 hcut
  have hX := A.F.var
  have hTξ : A.c.tor.T ∈ ξ := by rw [A.c.isTor.1]; exact one_mem ξ
  have hNξ : ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → Preserves p.τ (nonUnitsIn ξ) := fun p hp => by
    have := hSS ξ hξ p hp
    rwa [closureIdeal_self] at this
  obtain ⟨tor', htor'⟩ := hI.ex ξ ρ A.c.tor hρ (hT.keeps_sp A.c.isTor A.F.inv ξ hξ) (hNξ _ (Or.inl rfl)) hTξ
  have hUnit := hRU A ξ K' ρ φ r c hξ hρ hSS hPφ h1 hcut hU
  have hfam : ∀ m ∈ A.c.M, ∃ m' : PresentationFamily F'.X,
      (∀ R' ∈ F'.X, ∀ R, LiesOverInClosure A.F.X ρ R' R → (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt R, InducesPresentation ξ ρ p p') ∧
        ∀ p ∈ m.presentationsAt R, ∃ p' ∈ m'.presentationsAt R', InducesPresentation ξ ρ p p') ∧
      m'.StabilizesIdeal F'.X (pullback F'.X F'.π) ∧
      ∀ i, (m'.p i).T = 0 ∨ ∀ R' ∈ spec (m'.A i), (m'.p i).T ∈ monomials (pullback F'.X F'.π) R' := by
    intro m hm
    have hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p' := by
      intro i
      obtain ⟨hk, hTm, hsp⟩ := preserves_expansion_and_radius_mem_of_chartAlgebra_le hB hV hK hX hξ m i.1 i.2
      exact hI.ex ξ ρ _ hρ hk (hNξ _ (Or.inr ⟨m, hm, presentation_mem_presentationsAt_of_mem_spec m i.1 hsp⟩)) hTm
    exact ⟨restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX',
      restrictFamily_presentationsAt_correspond hB hK hAlg hI hRB hV hX hξ hρ m hex F'.X hX',
      restrictFamily_stable hB hK hAlg hI hRB hV hIc hId hX hξ hρ m hex F' hX' φ hπ' (hPφ.1.2 m hm) hPφ.2,
      restrictFamily_radius_mem_monomials hB hK hAlg hI hRB hV hId hX hξ hρ m hex F' hX' φ A.F.π hπ'
        (fun R hR => hId.pull_self hX A.F.idl hR) (fun R' hR' R hBel => (hUnit R' hR' R hBel).1) (A.c.rad m hm)⟩
  obtain ⟨M', hM'⟩ := exists_forall₂_of_forall_exists A.c.M hfam
  let c' : PresentationChain F' F'.X :=
    { tor := tor'
      isTor := hI.tor ξ ρ A.F.G F'.G A.c.tor tor' hpc htor' A.c.isTor
      M := M'
      πst := fun m' hm' => by
        obtain ⟨m, -, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        exact h.2.1
      rad := fun m' hm' => by
        obtain ⟨m, -, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        exact h.2.2
      commT := fun m' hm' R' hR' q' hq' => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ A.c.tor tor' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 htor' hind).2
          (A.c.commT m hm R hBel.1 q hq)
      blk := A.c.blk
      blk_le := hM'.length_eq ▸ A.c.blk_le
      comm := pairwise_of_forall₂ (List.forall₂_drop A.c.blk hM') A.c.comm
        (fun m₁ m₂ m₁' m₂' h₁ h₂ hc R' hR' p' hp' q' hq' => by
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨p, hp, hpi⟩ := (h₁.1 R' hR' R hBel).1 p' hp'
        obtain ⟨q, hq, hqi⟩ := (h₂.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ p p' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 hpi hqi).2 (hc R hBel.1 p hp q hq))
      commB := fun m₁' hm₁' m₂' hm₂' R' hR' p' hp' q' hq' => by
        obtain ⟨m₁, hm₁, h₁⟩ := exists_mem_of_forall₂_of_mem (List.forall₂_take A.c.blk hM') hm₁'
        obtain ⟨m₂, hm₂, h₂⟩ := exists_mem_of_forall₂_of_mem (List.forall₂_drop A.c.blk hM') hm₂'
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨p, hp, hpi⟩ := (h₁.1 R' hR' R hBel).1 p' hp'
        obtain ⟨q, hq, hqi⟩ := (h₂.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ p p' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 hpi hqi).2
          (A.c.commB m₁ hm₁ m₂ hm₂ R hBel.1 p hp q hq)
      abs := fun hb R' hR' l' hl' => by
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨l, hl, hind⟩ := InducedSeriesMaps.exists_forall₂_forall₂_of_forall₂_forall₂
          (S := fun (m : PresentationFamily A.F.X) p => p ∈ m.presentationsAt R) (T := InducesPresentation ξ ρ)
          (fun m m' p' h hp' => (h.1 R' hR' R hBel).1 p' hp') (List.forall₂_take A.c.blk hM') hl'
        exact InducedSeriesMaps.absorbsBySubstitution_of_isResidueMap ξ ρ hρ A.c.tor l tor' l' (List.Forall₂.cons htor' hind)
          (A.c.abs hb R hBel.1 l hl)
      unit := fun m' hm' R' hR' q' hq' hu => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        have hR'' : R' ∈ restrictSpace A.F.X ρ := hX' ▸ hR'
        obtain ⟨R, hBel, -⟩ := id hR''
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        have := (hUnit R' hR'' R hBel).2 m hm q hq tor' q' htor' hind hu
        refine logSubmersive_congr ?_ this.1
        rw [hId.pull_self F'.var F'.idl hR', hπ']
      rat := fun m' hm' R' hR' q' hq' hu => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        have hR'' : R' ∈ restrictSpace A.F.X ρ := hX' ▸ hR'
        obtain ⟨R, hBel, -⟩ := id hR''
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        have := ((hUnit R' hR'' R hBel).2 m hm q hq tor' q' htor' hind hu).2
        have e : pullback F'.X F'.π R' = restrictIdeal A.F.X ρ φ R' := by rw [hId.pull_self F'.var F'.idl hR', hπ']
        exact RationalScaling.isRationalAt_of_monomials_subset this fun x hx => ⟨hx.1, hx.2.1, e ▸ hx.2.2⟩ }
  refine ⟨F', c', hpp, ?_⟩
  exact { mem := hξ, res := hρ, X_eq := hX', π_eq := fun R' _ => by rw [hπ'], pc := hpc, tor := htor',
          lifts := hM'.imp (fun _ _ h => h.1) }

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
