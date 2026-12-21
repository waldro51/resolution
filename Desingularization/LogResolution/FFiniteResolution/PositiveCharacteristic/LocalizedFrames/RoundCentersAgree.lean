module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RescaledQuotientSeries

@[expose] public section

section SeparableExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
universe u
variable {k : Type u} [Field k]

section
open IntermediateField
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem generatesOverPthPowers_sumElim_of_isAlgIndepGenerators (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (hv : IsAlgIndepGenerators i ![T]) (hs : GeneratesOverPthPowers k x) :
    GeneratesOverPthPowers k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) := by
  unfold GeneratesOverPthPowers at hs ⊢
  refine Desingularization.LogResolution.FFiniteRings.PDegree.IsPGenerating.top_of_adjoin_eq_top i hs hv.2 ?_ ?_
  · rintro _ ⟨a, rfl⟩; exact ⟨Sum.inl a, rfl⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨Sum.inr (), by rw [Fin.fin_one_eq_zero a]; rfl⟩

end

theorem isAlgIndepGenerators_singleton_of_adjoin_eq_top {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {T : K'}
    (h1 : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (h2 : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) : IsAlgIndepGenerators i ![T] := by
  have hr : Set.range ![T] = Set.range (fun _ : Unit => T) := by
    ext x; simp [Set.range_const]
  refine ⟨?_, by rw [hr]; exact h2⟩
  have : (![T] : Fin 1 → K') = (fun _ : Unit => T) ∘ (fun _ : Fin 1 => ()) := by
    funext a; fin_cases a; rfl
  rw [this]
  exact h1.comp _ (fun a b _ => Subsingleton.elim a b)

theorem expansion_map_eq_rescaleRenameAlgHom (hB : PowerSeriesHomExtensionLaws k) (hSep : BirationalSubalgebras.LogCharts.LogCoordIsPBasis k) {K K' : Type u} [Field K] [Algebra k K] [Field K']
    [Algebra k K'] (i : K →ₐ[k] K') (T : K') {π : IdealSheaf k K} {y : Subalgebra k K} (hy : BirationalSubalgebras.IsPoint y)
    (C₂ : LogCoordinates y (π y)) (τ₂ : PowerSeriesHom k K (Fin C₂.r ⊕ Fin C₂.c ⊕ Fin C₂.d)) (hm₂ : IsConstantCoeffSection τ₂) (hT₂ : IsLogTaylorTranslation C₂ 1 τ₂)
    (q : LocalPresentation k K') (e₂ : (Fin C₂.r ⊕ Fin C₂.c ⊕ Fin C₂.d) ≃ Fin q.N)
    (he : ∀ a, q.τ (i (C₂.e a)) = C (i (C₂.e a)) * (1 + C T * X (e₂ (Sum.inl a))))
    (hyc : ∀ a, q.τ (i (C₂.y a)) = C (i (C₂.y a)) + C T * X (e₂ (Sum.inr (Sum.inl a))))
    (hW : ∀ a, q.τ (i (C₂.W a)) = C (i (C₂.W a)) + C T * X (e₂ (Sum.inr (Sum.inr a)))) :
    ∀ f, q.τ (i f) = BallTranslations.rescaleRenameAlgHom i T e₂.symm τ₂ f := by
  have hsep : GeneratesOverPthPowers k (coordinates C₂) := by
    apply BallTranslations.generatesOverPthPowers_of_range_eq _ (TaylorSubstitutionOfLogSubmersive.coordinates_separablyGenerate hSep hy C₂)
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]
  have h := hB.uniq (coordinates C₂) (q.τ.comp (i.restrictScalars (⊥ : Subfield k))) (BallTranslations.rescaleRenameAlgHom i T e₂.symm τ₂) hsep
    (fun f => by rw [AlgHom.comp_apply, q.id0, BallTranslations.constantCoeff_rescaleRenameAlgHom i T e₂.symm τ₂ hm₂]; rfl)
    (fun a => by
      have hx := BallTranslations.rescaleRenameAlgHom_apply_of_translates i T e₂.symm τ₂ (coordinates C₂) (isMonomialCoordinate C₂) (shiftsCoordinates_of_isLogTaylor C₂ τ₂ hT₂) (e₂ a)
      simp only [Equiv.symm_apply_apply] at hx
      rw [AlgHom.comp_apply, hx]
      rcases a with a | a | a
      · simpa [coordinates, isMonomialCoordinate] using he a
      · simpa [coordinates, isMonomialCoordinate] using hyc a
      · simpa [coordinates, isMonomialCoordinate] using hW a)
  intro f
  exact congrArg (fun φ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin q.N) K' => φ f) h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant

end SeparableExpansion

section ZeroConstantCoeffSubstitution

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
universe u
variable {k : Type u} [Field k]

theorem exists_hasZeroConstantCoeffIn_subst_of_isBallPresentation (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k) (hSep : BirationalSubalgebras.LogCharts.LogCoordIsPBasis k)
    (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') (T : K') (hv : IsAlgIndepGenerators i ![T]) {π : IdealSheaf k K} (hπ : ∀ R, π R ⊆ R) {y : Subalgebra k K}
    (hy : BirationalSubalgebras.IsPoint y) {z : Subalgebra k K'} (hTz : T ∈ z) (hyz : y.map i ≤ z) {q₁ q₂ : LocalPresentation k K'}
    (h₁ : IsBallPresentation i π y ![T] T q₁) (h₂ : IsBallPresentation i π y ![T] T q₂) :
    ∃ g : Fin q₁.N → MvPowerSeries (Fin q₂.N) K', HasZeroConstantCoeffIn (z : Set K') g ∧ ∀ f, q₂.τ f = subst g (q₁.τ f) := by
  obtain ⟨-, hv₁, C₁, e₁, he₁, hy₁, hW₁⟩ := h₁
  obtain ⟨-, hv₂, C₂, e₂, he₂, hy₂, hW₂⟩ := h₂
  have hπR := hπ y
  have hne := exists_mem_ne_zero_of_logCoordinates hMonomialsMemMono hy hπR C₁
  obtain ⟨τ₁, hm₁, hT₁, -⟩ := (hTP K π y hy C₁).1 1
  obtain ⟨τ₂, hm₂, hT₂, -⟩ := (hTP K π y hy C₂).1 1
  have hk₂ := preserves_of_isLogTaylorTranslation hTP hy C₂ τ₂ hm₂ hT₂
  have hp₂ := hasCoeffsIn_radicalIn_of_isLogTaylorTranslation hA hK hMonomialsMemMono hTP hy hπR C₂ τ₂ hm₂ hT₂
  have hnc := noConstantCoeff_coordinateIncrement hA hK hMonomialsMemMono C₁ τ₂ hy hπR hne hm₂ hk₂ hp₂
  have hψ := expansion_map_eq_rescaleRenameAlgHom hB hSep i T hy C₂ τ₂ hm₂ hT₂ q₂ e₂ he₂ hy₂ hW₂
  set x : Fin q₁.N → K' := fun j => i (coordinates C₁ (e₁.symm j)) with hx
  set ε : Fin q₁.N → Bool := fun j => isMonomialCoordinate C₁ (e₁.symm j) with hε
  set g : Fin q₁.N → MvPowerSeries (Fin q₂.N) K' := fun j => rescaledQuotientSeries i T e₂.symm (substitution C₁ τ₂ (e₁.symm j)) with hg
  have hsepA : GeneratesOverPthPowers k (coordinates C₁) := by
    apply BallTranslations.generatesOverPthPowers_of_range_eq _ (TaylorSubstitutionOfLogSubmersive.coordinates_separablyGenerate hSep hy C₁)
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]
  have hsep : GeneratesOverPthPowers k (Sum.elim x (fun _ : Unit => T)) :=
    BallTranslations.generatesOverPthPowers_of_range_eq (BallTranslations.range_sumElim_reindex e₁.symm (fun a => i (coordinates C₁ a)) T).symm
      (generatesOverPthPowers_sumElim_of_isAlgIndepGenerators i T (coordinates C₁) hv hsepA)
  have htr : Translates q₁.τ x ε X T := by
    intro j
    obtain ⟨a, rfl⟩ := e₁.surjective j
    simp only [hx, hε, Equiv.symm_apply_apply]
    rcases a with a | a | a
    · simpa [coordinates, isMonomialCoordinate] using he₁ a
    · simpa [coordinates, isMonomialCoordinate] using hy₁ a
    · simpa [coordinates, isMonomialCoordinate] using hW₁ a
  have hT1 : q₁.τ T = C T := by simpa using hv₁ 0
  have hT2 : q₂.τ T = C T := by simpa using hv₂ 0
  have hform : ∀ j, q₂.τ (x j) = if ε j then C (x j) * (1 + C T * g j) else C (x j) + C T * g j := by
    intro j
    simp only [hx, hε, hg]
    rw [hψ, BallTranslations.rescaleRenameAlgHom_apply, apply_coordinates_eq C₁ τ₂ (e₁.symm j)]
    have h0 := (hnc (e₁.symm j)).2
    split_ifs
    · simp only [map_mul, map_add, map_one, BallTranslations.rescaleRenameMap_C, one_mul]
      rw [rescaleRenameMap_eq_C_mul_rescaledQuotientSeries i T e₂.symm _ h0]
    · simp only [map_add, map_one, BallTranslations.rescaleRenameMap_C, one_mul]
      rw [rescaleRenameMap_eq_C_mul_rescaledQuotientSeries i T e₂.symm _ h0]
  refine ⟨g, fun j => ⟨hasCoeffsIn_rescaledQuotientSeries i T e₂.symm (hnc _).1 hTz hyz, constantCoeff_rescaledQuotientSeries i T e₂.symm _⟩, ?_⟩
  exact hB.fac q₁.τ q₂.τ x ε (fun _ : Unit => T) T g q₁.id0 q₂.id0 hsep htr (fun _ => ⟨hT1, hT2⟩)
    (fun j => constantCoeff_rescaledQuotientSeries i T e₂.symm _) hform

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant

end ZeroConstantCoeffSubstitution

section CoeffStabilityIndependentOfBall

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def CoeffStabilityIndependentOfBall : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) T (N : ℕ) (s₁ s₂ : IdealSheaf k A.K) (V₁ V₂ : BirationalSpace k A.K) z p₁ p₂,
  IsCubeOneVariable A B i T N → A.F.IsAdmissibleIdeal A.space s₁ → A.F.IsAdmissibleIdeal A.space s₂ → V₁ ⊆ normalizedBlowup A.space s₁ → V₂ ⊆ normalizedBlowup A.space s₂ → T ∈ z →
  BirationalSubalgebras.IsLocalSubalgebra z → (∃ y ∈ V₁ ∩ V₂, Dominates z (y.map i)) → IsBallPresentationAt i A.boundaryIdeal V₁ ![T] T z p₁ →
  IsBallPresentationAt i A.boundaryIdeal V₂ ![T] T z p₂ → ∀ S : Submodule z B.K, (∀ f ∈ S, HasCoeffsIn S (p₁.τ f)) → ∀ f ∈ S, HasCoeffsIn S (p₂.τ f)

variable {k}
theorem coeffStabilityIndependentOfBall_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : CoeffStabilityIndependentOfBall k := by
  intro A B i T N s₁ s₂ V₁ V₂ z p₁ p₂ hc hs₁ hs₂ hV₁ hV₂ hTz hz ⟨y, ⟨hy₁, hy₂⟩, hyz⟩ hb₁ hb₂ S hS f hf
  obtain ⟨-, R₁, hR₁, hd₁, q₁, hq₁, c₁, hrc₁, he₁⟩ := hb₁
  obtain ⟨-, R₂, hR₂, hd₂, q₂, hq₂, c₂, hrc₂, he₂⟩ := hb₂
  have hvar₁ := (L.normalizedBlowup.var A.F.var hs₁.1).1
  have hvar₂ := (L.normalizedBlowup.var A.F.var hs₂.1).1
  have hloc := BallPresentationCoeffInvariant.isLocalSubalgebra_comap i hz
  have e₁ : R₁ = y := L.var.dom_eq hvar₁ (hV₁ hR₁) (hV₁ hy₁) hloc (BallPresentationCoeffInvariant.dominates_comap_of_dominates_map i hd₁)
    (BallPresentationCoeffInvariant.dominates_comap_of_dominates_map i hyz)
  have e₂ : R₂ = y := L.var.dom_eq hvar₂ (hV₂ hR₂) (hV₂ hy₂) hloc (BallPresentationCoeffInvariant.dominates_comap_of_dominates_map i hd₂)
    (BallPresentationCoeffInvariant.dominates_comap_of_dominates_map i hyz)
  rw [e₁] at hq₁
  rw [e₂] at hq₂
  obtain ⟨Ay, hAy, hyA, -⟩ := L.var.pt hvar₁ (hV₁ hy₁)
  have hpt : BirationalSubalgebras.IsPoint y := ⟨Ay, hAy, hyA⟩
  have hv : IsAlgIndepGenerators i ![T] := BallPresentationCoeffInvariant.isAlgIndepGenerators_singleton_of_adjoin_eq_top hc.indep hc.gen
  obtain ⟨g, hg, hgf⟩ := BallPresentationCoeffInvariant.exists_hasZeroConstantCoeffIn_subst_of_isBallPresentation FC.seriesExpansion_exists FC.hSeriesHomExtension FC.keep L.monomialsMemMono L.sepBasis L.taylorPt i T hv
    (fun R => BirationalSubalgebras.LogCharts.UnitParts.pullback_boundaryIdeal_subset A.F R) hpt hTz hyz.1 hq₁ hq₂
  obtain ⟨hnc₁, h₁, hdet₁⟩ := hrc₁
  obtain ⟨c₁', hnc₁', hinv⟩ := FC.hSeriesHomExtension.inv c₁ (Fin.cast h₁.symm) hnc₁ hdet₁
  have hspan : spanIn z (S : Set B.K) = S := by
    simp [spanIn]
  have hq : q₁.τ f = subst c₁' (p₁.τ f) := by rw [he₁, hinv]
  have h0 : HasCoeffsIn (spanIn z (S : Set B.K)) (p₁.τ f) := by rw [hspan]; exact hS f hf
  have h1 := FC.seriesExpansion_exists.coefIn_subst hnc₁' h0
  rw [← hq] at h1
  have h2 := FC.seriesExpansion_exists.coefIn_subst hg h1
  rw [← hgf] at h2
  have h3 := FC.seriesExpansion_exists.coefIn_subst hrc₂.1 h2
  rw [← he₂, hspan] at h3
  exact h3

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end CoeffStabilityIndependentOfBall

section CoherentIdealMonotonicity

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundCentersAgreeOnOverlap
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isCoherentIdeal_mono {W V : BirationalSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal W J) (hV : V ⊆ W) : IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hV)

theorem isUnitIn_of_dominates {R R₁ : Subalgebra k K} (hd : Dominates R R₁) {f : K} (hf : IsUnitIn R₁ f) : IsUnitIn R f :=
  ⟨hd.1 hf.1, hf.2.1, hd.1 hf.2.2⟩

theorem hasCenter_of_dominates {w : SeminormPoint k K} {R R₁ : Subalgebra k K} (hw : w.HasCenterOn R) (hd : Dominates R R₁) :
    w.HasCenterOn R₁ := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h (isUnitIn_of_dominates hd hu)
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

theorem radicalIn_mono {R : Subalgebra k K} {I I' : Set K} (h : I ⊆ spanIn R I') : radicalIn R I ⊆ radicalIn R I' := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  have hle : Submodule.span R I ≤ Submodule.span R I' := by
    rw [Submodule.span_le]
    exact h
  exact hle hn

theorem spanIn_spanIn (R : Subalgebra k K) (I : Set K) : spanIn R (spanIn R I) = spanIn R I := by
  simp [spanIn, Submodule.span_span]
end

theorem forall₂_exists_of_mem_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hP⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem forall₂_exists_of_mem_left {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hP⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hP⟩

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem isLocalSubalgebra_of_mem_variety (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := L.var.pt hW hR
  exact (L.base.spec_iff.1 hRA).1

theorem pullback_self_eq_spanIn (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) (J : IdealSheaf k K) : pullback W J R = spanIn R (J R) := by
  have hloc := isLocalSubalgebra_of_mem_variety L hW hR
  have hs : {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ J R₀} = J R := by
    ext f
    constructor
    · rintro ⟨R₀, hR₀, hd, hf⟩
      have hEq : R = R₀ := L.var.dom_eq hW hR hR₀ hloc ⟨le_rfl, subset_rfl⟩ hd
      rwa [hEq]
    · intro hf
      exact ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩
  unfold pullback
  rw [hs]

theorem isOpenIn_setOf_dominates_map (L : CommutativeAlgebraHypotheses k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    {X X' W' : BirationalSpace k K'} (hX : IsNormalSeparatedVariety X) (hX' : IsOpenIn X' W') {V W : BirationalSpace k K} (hV : IsOpenIn V W) :
    IsOpenIn {z | z ∈ X ∧ z ∈ X' ∧ ∃ y ∈ V, Dominates z (y.map i)} X := by
  refine ⟨fun z hz => hz.1, ?_⟩
  rintro z ⟨hzX, hzX', y, hyV, hd⟩
  obtain ⟨Ay, hAy, hyA, hAyV⟩ := hV.2 y hyV
  have hU := (L.var.above hX (hAy.1.map i)).1
  have hUX' := L.var.inter hU hX'
  have hle : Ay.map i ≤ z :=
    (Subalgebra.map_mono (L.base.spec_iff.1 hyA).2.1).trans hd.1
  obtain ⟨A', hA', hzA', hA'sub⟩ := hUX'.2 z ⟨⟨hzX, hle⟩, hzX'⟩
  refine ⟨A', hA', hzA', fun R hR => ?_⟩
  obtain ⟨⟨hRX, hRle⟩, hRX'⟩ := hA'sub hR
  refine ⟨hRX, hRX', ?_⟩
  have hloc := BallPresentationCoeffInvariant.isLocalSubalgebra_comap i (isLocalSubalgebra_of_mem_variety L hX hRX)
  have hle' : Ay ≤ R.comap i := fun x hx => hRle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨y', ⟨hy'A, hdom⟩, -⟩ := L.base.centre hloc hle'
  exact ⟨y', hAyV hy'A, BallPresentationCoeffInvariant.dominates_map_of_dominates_comap i hdom⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundCentersAgreeOnOverlap

end CoherentIdealMonotonicity

section RoundCentersAgree

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundCentersAgreeOnOverlap
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem roundCentersAgree_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (_C : OrderCalculus k) (FC : FamilyHypotheses k) : RoundCentersAgreeOnOverlap k := by
  intro A B i T N s₀ V₀ C₀ c₀ J₀ c₀' s₁ V₁ C₁ c₁ J₁ c₁' hb₀ ha₀ hb₁ ha₁ ht₀ ht₁ σ hσ
  have var0 : IsNormalSeparatedVariety C₀.X := C₀.var
  have var1 : IsNormalSeparatedVariety C₁.X := C₁.var
  have hVV : IsOpenIn (V₀ ∩ V₁) (normalizedBlowup A.space s₀) := L.var.inter hb₀.op hb₁.op
  set O : BirationalSpace k B.K := {z | z ∈ C₁.X ∧ z ∈ C₀.X ∧ ∃ y ∈ V₀ ∩ V₁, Dominates z (y.map i)} with hO
  have hO₁ : IsOpenIn O C₁.X := isOpenIn_setOf_dominates_map L i var1 hb₀.loc.op hVV
  have hO₀ : IsOpenIn O C₀.X := by
    have h := isOpenIn_setOf_dominates_map L i var0 hb₁.loc.op hVV
    have e : O = {z | z ∈ C₀.X ∧ z ∈ C₁.X ∧ ∃ y ∈ V₀ ∩ V₁, Dominates z (y.map i)} := by
      ext z; simp only [hO, Set.mem_ofPred_eq]; tauto
    rw [e]; exact h
  have htop : Dominates (⊤ : Subalgebra k B.K) ((⊤ : Subalgebra k A.K).map i) := by
    apply BallPresentationCoeffInvariant.dominates_map_of_dominates_comap
    refine ⟨fun x _ => Algebra.mem_top, ?_⟩
    rintro f ⟨-, hf⟩
    exact ⟨Algebra.mem_top, fun hu => hf ⟨Algebra.mem_top, hu.2.1, Algebra.mem_top⟩⟩
  have hne : O.Nonempty := ⟨⊤, L.var.top var1, L.var.top var0, ⊤, ⟨ht₀, ht₁⟩, htop⟩
  have varO : IsNormalSeparatedVariety O := L.var.openVar B.K O C₁.X var1 hO₁ hne
  have hInv : IsStable c₀' C₀.X σ := ⟨hσ.1.1, hσ.1.2.1, hσ.2⟩
  have hEqv := (FC.chainProperties.isEquivariant_and_blowup_of_isStable c₀' var0 C₀.inv hInv).1
  have hJ : IsStrictlyStable c₀' C₀.X (BirationalSubalgebras.integralClosureIdeal σ) := (FC.stability.icl_rad c₀' var0 C₀.inv hEqv hInv).1
  obtain ⟨m₀, hM₀, hm₀⟩ := ha₀
  obtain ⟨m₁, hM₁, hm₁⟩ := ha₁
  have htor : c₁'.tor = c₀'.tor :=
    FC.tor.congr (hb₁.loc.G_eq ▸ c₁'.isTor) (hb₀.loc.G_eq ▸ c₀'.isTor)
  have hT : ∀ z ∈ C₀.X, T ∈ z := by
    intro z hz
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hb₀.loc.op.1 hz
    exact hd.1 ((Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hb₀.cube).2.2.2.2.2.1 () |>.2 R hR).1
  have hSO : IsStrictlyStable c₁' O (BirationalSubalgebras.integralClosureIdeal σ) := by
    refine ⟨isCoherentIdeal_mono hJ.1 (fun z hz => hz.2.1), ?_⟩
    intro R hR p hp
    have hR0 : R ∈ C₀.X := hR.2.1
    have hR1 : R ∈ C₁.X := hR.1
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · rw [htor]; exact hJ.2 R hR0 _ (Or.inl rfl)
    · rw [hM₁] at hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨mB, hmB, hBm⟩ := forall₂_exists_of_mem_right hb₁.loc.lifts hm
        obtain ⟨m', hm', hBm'⟩ := forall₂_exists_of_mem_left hb₀.loc.lifts hmB
        have hp' : p ∈ m'.presentationsAt R := by rw [hBm' R hR0, ← hBm R hR1]; exact hpm
        exact hJ.2 R hR0 p (Or.inr ⟨m', by rw [hM₀]; exact List.mem_append_left _ hm', hp'⟩)
      · rw [List.mem_singleton] at hm
        subst hm
        obtain ⟨p₀, hp₀⟩ := FC.chainProperties.at_ne m₀ var0 hR0
        have hk₀ := hJ.2 R hR0 p₀ (Or.inr ⟨m₀, by rw [hM₀]; simp, hp₀⟩)
        have hsp : ((Submodule.span R (BirationalSubalgebras.integralClosureIdeal σ R) : Submodule R B.K) : Set B.K) = BirationalSubalgebras.integralClosureIdeal σ R :=
          L.icl.span.1
        have hbs := coeffStabilityIndependentOfBall_of_familyHypotheses L FC A B i T N s₀ s₁ V₀ V₁ R p₀ p hb₀.cube hb₀.st.1 hb₁.st.1 hb₀.op.1
          hb₁.op.1 (hT R hR0) (isLocalSubalgebra_of_mem_variety L var0 hR0) hR.2.2 (hm₀ R hR0 p₀ hp₀) (hm₁ R hR1 p hpm)
          (Submodule.span R (BirationalSubalgebras.integralClosureIdeal σ R))
        intro f hf
        have h := hbs (fun g hg => by
          have hg' : g ∈ BirationalSubalgebras.integralClosureIdeal σ R := by rw [← hsp]; exact hg
          rw [hsp]; exact hk₀ g hg') f (Submodule.subset_span hf)
        rwa [hsp] at h
  have hτS : IsStrictlyStable c₁' C₁.X (extendFromOpen O (BirationalSubalgebras.integralClosureIdeal σ)) := FC.stability.close c₁' var1 C₁.inv varO hSO
  obtain ⟨⟨hτI, hτG, hτst⟩, -⟩ := (FC.stability.sinv c₁' var1 C₁.inv).1 hτS
  have hcg := L.closeGen var1 varO hSO.1
  have hπI : IsCoherentIdeal C₁.X (pullback C₁.X C₁.π) := ((L.model.var (L.model.self C₁).1).2.2.2.1).1
  have hpull : ∀ R ∈ O, pullback C₁.X (pullback C₁.X C₁.π) R = pullback C₀.X C₀.π R := by
    intro R hR
    rw [pullback_self_eq_spanIn L var1 hR.1, pullback_self_eq_spanIn L var1 hR.1, spanIn_spanIn, pullback_self_eq_spanIn L var0 hR.2.1,
      hb₁.loc.π_eq R hR.1, hb₀.loc.π_eq R hR.2.1]
  have hcos : IsCosupportedIn O (BirationalSubalgebras.integralClosureIdeal σ) (pullback C₁.X (pullback C₁.X C₁.π)) := by
    intro R hR
    rw [hpull R hR]
    refine (hσ.1.2.2 R hR.2.1).trans (radicalIn_mono ?_)
    intro f hf
    exact Submodule.subset_span (L.icl.span.2.2.1 (Submodule.subset_span hf))
  have hτ : c₁'.IsStableIdeal C₁.X (extendFromOpen O (BirationalSubalgebras.integralClosureIdeal σ)) := ⟨⟨hτI, hτG, hcg.2.2.1 _ hπI hcos⟩, hτst⟩
  refine ⟨extendFromOpen O (BirationalSubalgebras.integralClosureIdeal σ), hτ, ?_⟩
  rintro z ⟨hz0, hz1⟩ ⟨y, hy, hdy⟩ u hu R
  have hzO : z ∈ O := ⟨hz1, hz0, y, hy, hdy⟩
  have hcz : u.HasCenterOn z := by
    obtain ⟨-, -, R', hR', hc⟩ := hu
    rw [Set.mem_singleton_iff] at hR'
    rwa [hR'] at hc
  have hn1 := (L.normalizedBlowup.res var1 hτI hO₁).1
  have hn0 := (L.normalizedBlowup.res var0 hσ.1.1 hO₀).1
  have hicl : normalizedBlowup O σ = normalizedBlowup O (extendFromOpen O (BirationalSubalgebras.integralClosureIdeal σ)) :=
    L.nbl2.icl varO (isCoherentIdeal_mono hσ.1.1 fun z hz => hz.2.1) (isCoherentIdeal_mono hτI fun z hz => hz.1) (fun R hR => by
      rw [hcg.2.1 R hR]
      exact (L.icl.span.2.2.2).symm)
  constructor
  · rintro ⟨hR, hc⟩
    have hd : Dominates R z := by
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
      have e : R₁ = z := L.valuation_point.cen_uniq var1 hR₁ hz1 (hasCenter_of_dominates hc hd) hcz
      rwa [e] at hd
    have hR' : R ∈ normalizedBlowup O (extendFromOpen O (BirationalSubalgebras.integralClosureIdeal σ)) := by rw [hn1]; exact ⟨hR, z, hzO, hd⟩
    rw [← hicl, hn0] at hR'
    exact ⟨hR'.1, hc⟩
  · rintro ⟨hR, hc⟩
    have hd : Dominates R z := by
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
      have e : R₁ = z := L.valuation_point.cen_uniq var0 hR₁ hz0 (hasCenter_of_dominates hc hd) hcz
      rwa [e] at hd
    have hR' : R ∈ normalizedBlowup O σ := by rw [hn0]; exact ⟨hR, z, hzO, hd⟩
    rw [hicl, hn1] at hR'
    exact ⟨hR'.1, hc⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end RoundCentersAgree
