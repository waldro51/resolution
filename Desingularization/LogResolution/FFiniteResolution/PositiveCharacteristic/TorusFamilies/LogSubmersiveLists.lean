module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation

@[expose] public section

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
