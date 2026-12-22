module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DominationSpectrum
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets

@[expose] public section

section BallInLogCoordinates

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_isBallPresentation_isReparametrization (hBallTranslationProperties : BallTranslationProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} (hv : IsAlgIndepGenerators i ![T]) (π : IdealSheaf k K) {y : Subalgebra k K} (hgood : IsLogRegular π y)
    (hPt : IsPoint y) (hπ : π y ⊆ y) (hne : ∃ f ∈ π y, f ≠ 0) {z : Subalgebra k K'} (hle : y.map i ≤ z) (hT : T ∈ z)
    {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool} {τ₀ : PowerSeriesHom k K σ} {p : LocalPresentation k K'} {e : Fin p.N ≃ σ}
    (hL : IsLogCoordinateSystem π y x ε τ₀) (hb : IsBallTranslation i x ε T p e) :
    ∃ p'', IsBallPresentation i π y ![T] T p'' ∧ ∃ c, IsReparametrization z c ∧ ∀ f, p.τ f = subst c (p''.τ f) := by
  have cy := hgood.some
  obtain ⟨τ₀', hL'⟩ := (hBallTranslationProperties.pt π y cy hPt hπ hne).1
  obtain ⟨p'', e'', hb'', -, -⟩ := hBallTranslationProperties.ex i T _ _ τ₀' hv hL'.move hL'.tr hL'.sep
  refine ⟨p'', (hBallTranslationProperties.pres_iff i T π y p'').2 ⟨cy, e'', hb''⟩, ?_⟩
  exact hBallTranslationProperties.rel i T π y z _ _ τ₀' x ε τ₀ p'' p e'' e hv hL' hL hb'' hb hle hT

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem T_mem_of_mem_space (h : IsBallLocalization A B i T N s V C c J') (hCF : CubeProperties k) {z} (hz : z ∈ C.X) : T ∈ z := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h.loc.op.1 hz
  exact hdom.1 (((hCF A B i Unit (fun _ => T) (fun _ => N) h.cube).2.2.2.2.2.1 ()).2 R hR).1

theorem isNormalSeparatedVariety_normalizedBlowup (h : IsBallLocalization A B i T N s V C c J') (hNormalizedBlowupProperties : NormalizedBlowupProperties k) : IsNormalSeparatedVariety (normalizedBlowup A.space s) :=
  (hNormalizedBlowupProperties.var A.F.var h.st.1.1).1

theorem isOpenIn_self (h : IsBallLocalization A B i T N s V C c J') : IsOpenIn V V :=
  ⟨subset_rfl, fun R hR => let ⟨affineChart, h1, h2, h3⟩ := h.op.2 R hR; ⟨affineChart, h1, h2, h3⟩⟩

theorem liesOver_space (h : IsBallLocalization A B i T N s V C c J') : LiesOver V A.space := fun R hR => by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h.op.1 hR
  exact ⟨R0, hR0, hdom⟩

theorem isCoherentIdeal_boundaryIdeal (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties k) : IsCoherentIdeal V A.boundaryIdeal :=
  (hIdealSheafProperties.pull_idl A.F.var (isOpenIn_self h) (liesOver_space h) A.F.idl).1

theorem isPoint_and_boundaryIdeal_nontrivial_of_mem (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties k) {y} (hy : y ∈ V) :
    IsPoint y ∧ A.boundaryIdeal y ⊆ y ∧ ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := by
  obtain ⟨h1, -, T0, -, ⟨f, hf, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenIn_self h) (isCoherentIdeal_boundaryIdeal h hIdealSheafProperties) hy
  refine ⟨?_, h1, f, ?_, hf0⟩
  · obtain ⟨affineChart, hA0, hyA0, -⟩ := h.op.2 y hy
    exact ⟨affineChart, hA0, hyA0⟩
  · rw [hT]
    exact Submodule.subset_span hf

theorem isLocalSubalgebra_of_mem_space (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) {z} (hz : z ∈ C.X) : BirationalSubalgebras.IsLocalSubalgebra z := by
  obtain ⟨A1, -, hzA1, -⟩ := hVar.pt C.var hz
  exact isLocalSubalgebra_of_mem_spec hB hzA1

def IsBallInLogCoords (i : A.K →ₐ[k] B.K) (T : B.K) (V : BirationalSpace k A.K) (A' : Subalgebra k B.K) (p : LocalPresentation k B.K) : Prop :=
  ∀ R' ∈ spec A', ∀ y' ∈ V, Dominates R' (y'.map i) → ∃ (σ : Type) (_ : Fintype σ) (x : σ → A.K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom k A.K σ) (e : Fin p.N ≃ σ), IsLogCoordinateSystem A.boundaryIdeal y' x ε τ₀ ∧ IsBallTranslation i x ε T p e

theorem preserves_of_isBallInLogCoords (h : IsBallLocalization A B i T N s V C c J') (hB : SubalgebraSpecProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hBallTranslationProperties : BallTranslationProperties k)
    (hSA : PowerSeriesMapProperties k) (hCF : CubeProperties k)
    (H : ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → Preserves p.τ z)
    {A' : Subalgebra k B.K} (hA'X : spec A' ⊆ C.X) {p : LocalPresentation k B.K} (hP : IsBallInLogCoords i T V A' p) :
    Preserves p.τ A' := by
  intro f hf d
  refine hB.mem_local.2 fun R' hR' => ?_
  obtain ⟨y', hy', hdom⟩ := h.ov R' (hA'X hR')
  obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP R' hR' y' hy' hdom
  obtain ⟨hPt, hπ, hne⟩ := isPoint_and_boundaryIdeal_nontrivial_of_mem h hIdealSheafProperties hy'
  obtain ⟨p'', hbp, c, hc, heq⟩ := exists_isBallPresentation_isReparametrization hBallTranslationProperties i (isAlgIndepGenerators_of_cube h.cube) A.boundaryIdeal (h.good y' hy') hPt hπ hne
    hdom.1 (T_mem_of_mem_space h hCF (hA'X hR')) hL hb
  have hk := H R' (hA'X hR') y' hy' hdom p'' hbp f (le_of_mem_spec hB hR' hf)
  rw [heq]
  have : HasCoeffsIn (spanIn R' {1}) (p''.τ f) := fun d => mem_spanIn_singleton_one_iff.2 (hk d)
  exact mem_spanIn_singleton_one_iff.1 (hSA.coefIn_subst hc.1 this d)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily

end BallInLogCoordinates

section BallTranslationAdapted

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isAdaptedToChart_of_isBallTranslation (hBA : BallCarrier k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} {π : IdealSheaf k K} {Ay : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : LogCharts.IsLogChart π Ay e Q y W a₀) (hvars : IsAlgIndepGenerators i ![T]) {p : LocalPresentation k K'}
    {eb : Fin p.N ≃ (Fin r ⊕ Fin c ⊕ Fin d)} (hball : IsBallTranslation i (logCoords e y W) (logCoordFlags r c d) T p eb)
    (hε : ∀ a, p.ε a = logCoordFlags r c d (eb a)) {A' : Subalgebra k K'} (hA' : GlobalPresentations.IsAffineChart A') (hle : Ay.map i ≤ A')
    (hT : T ∈ A') (hkeep : Preserves p.τ A') : p.IsAdaptedToChart A' := by
  have hPG := hLC.2.2.2.2.1
  have hTp : p.T = T := hball.1
  set A₀ : Subalgebra k K' := Algebra.adjoin k (i '' (Ay : Set K) ∪ (∅ : Set K'))
  have hA₀ : A₀ ≤ A' := Algebra.adjoin_le (by
    rintro _ (⟨x, hx, rfl⟩ | h)
    · exact hle ⟨x, hx, rfl⟩
    · exact h.elim)
  have hPG' : IsPGenerating A₀ (i '' ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W)) :=
    IsPGenerating.adjoin_image_union i hPG (fun x hx => ⟨x, hx, rfl⟩) (Set.empty_subset _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact Algebra.subset_adjoin (Or.inl ⟨x, hPG.2.1 hx, rfl⟩))
  refine hBA A₀ A' p (fun a => i (logCoords e y W (eb a))) ![T] hA' hA₀
    (hTp ▸ hT) hkeep ?_ ?_ ?_ ?_ ?_
  · intro a; rw [hε a, hTp]; exact hball.2 a
  · intro b
    have hb : (![T] : Fin 1 → K') b = T := by fin_cases b; rfl
    rw [hb]; have := p.apply_radius; rwa [hTp] at this
  · rw [eq_top_iff, ← hvars.2, IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hLC.1.2.1 x
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Or.inl (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))))
        (IntermediateField.subset_adjoin _ _ (Or.inl (Algebra.subset_adjoin (Or.inl ⟨b, hb, rfl⟩))))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)
  · refine ⟨i '' ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W), hPG', ?_⟩
    rintro _ ⟨f, ((⟨a, -, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩), rfl⟩
    · right
      refine ⟨fun j => Sum.elim a (fun _ => (0 : ℤ)) (eb j), fun j hj => ?_, ?_⟩
      · rw [hε j] at hj
        rcases h : eb j with t | t
        · rw [h] at hj; simp [logCoordFlags] at hj
        · simp [h]
      · have := Equiv.prod_comp eb (fun s => i (logCoords e y W s) ^ Sum.elim a (fun _ => (0 : ℤ)) s)
        rw [this, Fintype.prod_sum_type]
        simp [logCoords, LogCharts.laurentMonomial, map_prod, map_zpow₀]
    · left; exact ⟨eb.symm (Sum.inr (Sum.inl j)), by rw [hε]; simp [logCoordFlags], by simp [logCoords]⟩
    · left; exact ⟨eb.symm (Sum.inr (Sum.inr j)), by rw [hε]; simp [logCoordFlags], by simp [logCoords]⟩
  · intro j hj
    rw [hε j] at hj
    rcases h : eb j with t | t
    · simp [logCoords]
    · rw [h] at hj; simp [logCoordFlags] at hj
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily

end BallTranslationAdapted

section AffineChartBalls

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem exists_affineChart_isBallInLogCoords (h : IsBallLocalization A B i T N s V C c J') (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k)
    (hBallTranslationProperties : BallTranslationProperties k) (hSA : PowerSeriesMapProperties k) (hCF : CubeProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hBA : BallCarrier k)
    (H : ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → Preserves p.τ z)
    {z : Subalgebra k B.K} (hz : z ∈ C.X) :
    ∃ (A' : Subalgebra k B.K) (p : LocalPresentation k B.K), z ∈ spec A' ∧ GlobalPresentations.IsAffineChart A' ∧ spec A' ⊆ C.X ∧ p.T = T ∧
      p.IsAdaptedToChart A' ∧ p.IsGroupLaw ∧ (∃ R₁ ∈ V, IsBallPresentation i A.boundaryIdeal R₁ ![T] T p) ∧ IsBallInLogCoords i T V A' p := by
  have hv := isAlgIndepGenerators_of_cube h.cube
  obtain ⟨y, hyV, hdom⟩ := h.ov z hz
  have cy : LogCoordinates y (A.boundaryIdeal y) := (h.good y hyV).some
  obtain ⟨affineChart, hA0, hyA0, hA0V⟩ := h.op.2 y hyV
  obtain ⟨S, hSfin, hSA0, -, hSgen⟩ := isCoherentIdeal_boundaryIdeal h hIdealSheafProperties affineChart hA0 hA0V
  obtain ⟨s0, hs0, hs0u, a₀, hLC⟩ := hGC A.K A.boundaryIdeal affineChart y hA0 hyA0 ⟨S, hSfin, hSA0, hSgen⟩ cy
  obtain ⟨-, hspecAy⟩ := hB.away_chart hA0 hs0 hs0u.2.1
  have hAyV : spec (localizationAway affineChart s0) ⊆ V := by
    rw [hspecAy]
    exact fun R hR => hA0V hR.1
  have hyAy : y ∈ spec (localizationAway affineChart s0) := by
    rw [hspecAy]
    exact ⟨hyA0, hs0u⟩
  obtain ⟨τ₀, -, hLS⟩ := hBallTranslationProperties.chart A.boundaryIdeal (localizationAway affineChart s0) cy.e cy.Q cy.y cy.W a₀ hLC
  obtain ⟨-, hπy, -⟩ := isPoint_and_boundaryIdeal_nontrivial_of_mem h hIdealSheafProperties hyV
  have hLy := hLS y hyAy hπy
  obtain ⟨p, eb, hball, hε, hgrp⟩ := hBallTranslationProperties.ex i T _ _ τ₀ hv hLy.move hLy.tr hLy.sep
  obtain ⟨Γ, hΓfin, hΓ⟩ := Subalgebra.fg_def.1 hLC.1.1
  obtain ⟨A1, hA1, hzA1, hA1X⟩ := hVar.pt C.var hz
  have hsub : (i '' Γ ∪ {T}) ⊆ z := by
    rintro _ (⟨g, hg, rfl⟩ | hg)
    · have hgA : g ∈ localizationAway affineChart s0 := by
        rw [← hΓ]
        exact Algebra.subset_adjoin hg
      exact hdom.1 ((map_mem_map_iff i).2 (le_of_mem_spec hB hyAy hgA))
    · rw [Set.mem_singleton_iff.1 hg]
      exact T_mem_of_mem_space h hCF hz
  obtain ⟨f, hfA1, hfu, hfsub⟩ := hB.spread hzA1 ((hΓfin.image i).union (Set.finite_singleton T)) hsub
  obtain ⟨hA'c, hspecA'⟩ := hB.away_chart hA1 hfA1 hfu.2.1
  have hA'X : spec (localizationAway A1 f) ⊆ C.X := by
    rw [hspecA']
    exact fun R hR => hA1X hR.1
  have hle : (localizationAway affineChart s0).map i ≤ localizationAway A1 f := by
    rw [← hΓ, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    exact fun x hx => hfsub (Or.inl hx)
  have hTA' : T ∈ localizationAway A1 f := hfsub (Or.inr rfl)
  have hP : IsBallInLogCoords i T V (localizationAway A1 f) p := by
    intro R' hR' y' hy' hdom'
    have hy'Ay := mem_spec_of_dominates_map hB hVar i (isNormalSeparatedVariety_normalizedBlowup h hNormalizedBlowupProperties) (hAyV.trans h.op.1) (isLocalSubalgebra_of_mem_spec hB hR')
      (hle.trans (le_of_mem_spec hB hR')) (h.op.1 hy') hdom'
    exact ⟨_, inferInstance, _, _, τ₀, eb, hLS y' hy'Ay (isPoint_and_boundaryIdeal_nontrivial_of_mem h hIdealSheafProperties hy').2.1, hball⟩
  refine ⟨localizationAway A1 f, p, ?_, hA'c, hA'X, hball.1, ?_, hgrp,
    ⟨y, hyV, (hBallTranslationProperties.pres_iff i T A.boundaryIdeal y p).2 ⟨cy, eb, hball⟩⟩, hP⟩
  · rw [hspecA']
    exact ⟨hzA1, hfu⟩
  · exact isAdaptedToChart_of_isBallTranslation hBA i hLC hv hball hε hA'c hle hTA' (preserves_of_isBallInLogCoords h hB hIdealSheafProperties hBallTranslationProperties hSA hCF H hA'X hP)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily

end AffineChartBalls

section BallFamily

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_family_of_balls (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hBallTranslationProperties : BallTranslationProperties k) (hSA : PowerSeriesMapProperties k)
    (hCF : CubeProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hBA : BallCarrier k) : ExistsBallFamily k := by
  intro A B i T N s V C c J' h H
  have hv := isAlgIndepGenerators_of_cube h.cube
  choose A' p hzA' hA'c hA'X hT hAlg hGrp hR₁ hP using
    fun (z : C.X) => exists_affineChart_isBallInLogCoords h hB hVar hIdealSheafProperties hNormalizedBlowupProperties hBallTranslationProperties hSA hCF hGC hBA H z.2
  obtain ⟨S, hSfin, hScov⟩ := hVar.subcover (fun z : C.X => spec (A' z)) C.var
    (fun z => ⟨hA'X z, fun R hR => ⟨A' z, hA'c z, hR, subset_rfl⟩⟩)
  have := hSfin.to_subtype
  let eqv := Finite.equivFin S
  let idx : Fin (Nat.card S) → C.X := fun l => (eqv.symm l).1
  have hcompat : ∀ l l', ∀ R ∈ spec (A' (idx l)) ∩ spec (A' (idx l')), (p (idx l)).T = (p (idx l')).T ∧
      ∃ cc, IsReparametrization R cc ∧ ∀ f, (p (idx l')).τ f = subst cc ((p (idx l)).τ f) := by
    intro l l' R ⟨hRl, hRl'⟩
    refine ⟨(hT _).trans (hT _).symm, ?_⟩
    have hRX := hA'X _ hRl
    obtain ⟨y', hy', hdom'⟩ := h.ov R hRX
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP _ R hRl y' hy' hdom'
    obtain ⟨σ', _, x', ε', τ₀', e', hL', hb'⟩ := hP _ R hRl' y' hy' hdom'
    exact hBallTranslationProperties.rel i T A.boundaryIdeal y' R x ε τ₀ x' ε' τ₀' _ _ e e' hv hL hL' hb hb' hdom'.1 (T_mem_of_mem_space h hCF hRX)
  let m : PresentationFamily C.X :=
    { ι := Fin (Nat.card S), fin := inferInstance, A := fun l => A' (idx l), p := fun l => p (idx l),
      chart := fun l => ⟨hA'c _, hA'X _, hAlg _, hGrp _⟩,
      cover := by
        intro R hR
        have hR' : R ∈ ⋃ z, spec (A' z) := Set.mem_iUnion.2 ⟨⟨R, hR⟩, hzA' _⟩
        rw [hScov] at hR'
        obtain ⟨z, hzS, hRz⟩ := Set.mem_iUnion₂.1 hR'
        refine ⟨eqv ⟨z, hzS⟩, ?_⟩
        show R ∈ spec (A' (eqv.symm (eqv ⟨z, hzS⟩)).1)
        rw [eqv.symm_apply_apply]; exact hRz,
      compat := hcompat }
  refine ⟨m, fun l => hT _, ?_⟩
  intro z hz q hq
  obtain ⟨l, rfl, R₀, hR₀, hdomz⟩ := hq
  have hzl : z ∈ spec (A' (idx l)) := by
    have := hVar.dom_eq C.var hz (hA'X _ hR₀) (isLocalSubalgebra_of_mem_space hB hVar hz) ⟨le_rfl, subset_rfl⟩ hdomz
    rw [this]; exact hR₀
  refine ⟨⟨hR₁ _, ?_⟩, fun y hy hdom => hP _ z hzl y hy hdom⟩
  obtain ⟨y', hy', hdom'⟩ := h.ov z hz
  obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP _ z hzl y' hy' hdom'
  obtain ⟨hPt, hπ, hne⟩ := isPoint_and_boundaryIdeal_nontrivial_of_mem h hIdealSheafProperties hy'
  obtain ⟨p'', hbp, cc, hcc, heq⟩ := exists_isBallPresentation_isReparametrization hBallTranslationProperties i hv A.boundaryIdeal (h.good y' hy') hPt hπ hne hdom'.1
    (T_mem_of_mem_space h hCF hz) hL hb
  exact ⟨y', hy', hdom', p'', hbp, cc, hcc, heq⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end BallFamily
