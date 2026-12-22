module

public import Desingularization.StrictNormalCrossings
public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.EffectiveCartierLocus
public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LocallyPrincipalIdeal

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

namespace PrincipalBlowupIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_spanIn_singleton_eq_span_singleton {R : Subalgebra k K} (g : K) :
    (Submodule.span R (spanIn R {g}) : Submodule R K) = Submodule.span R {g} := by
  unfold spanIn; exact Submodule.span_eq _

theorem powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton {R : Subalgebra k K} (I : IdealSheaf k K) {g : K} (h : I R = spanIn R {g}) (n : ℕ) :
    powIdeal I n R = spanIn R {g ^ n} := by
  unfold powIdeal
  rw [h, span_spanIn_singleton_eq_span_singleton, Submodule.span_pow, Set.singleton_pow]
  rfl

theorem spanIn_mul_spanIn_singleton_eq_spanIn_singleton_mul {R : Subalgebra k K} {p q : K} :
    spanIn R {f | ∃ a ∈ spanIn R {p}, ∃ b ∈ spanIn R {q}, f = a * b} = spanIn R {p * q} := by
  show ((Submodule.span R {f | ∃ a ∈ spanIn R {p}, ∃ b ∈ spanIn R {q}, f = a * b} : Submodule R K) : Set K) =
    ((Submodule.span R {p * q} : Submodule R K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hb
    refine Submodule.mem_span_singleton.2 ⟨r * r', ?_⟩
    simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨p, Submodule.subset_span rfl, q, Submodule.subset_span rfl, rfl⟩

theorem mulIdeal_powIdeal_integralClosureIdeal_eq_spanIn_singleton [Desingularization.LogResolution.FFiniteCharPos k] {R : Subalgebra k K} (hN : IsNormal R) (I J : IdealSheaf k K) {g₁ g₂ : K}
    (h₁ : I R = spanIn R {g₁}) (h₂ : J R = spanIn R {g₂}) (s d : ℕ) :
    mulIdeal (powIdeal I s) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (powIdeal J d)) R = spanIn R {g₁ ^ s * g₂ ^ d} := by
  have hicl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (powIdeal J d) R = spanIn R {g₂ ^ d} := by
    show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (powIdeal J d R) = _
    rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton J h₂ d, (StructuralProperties.integralClosureProperties k).span.2.1, (StructuralProperties.integralClosureProperties k).princ hN]
  show spanIn R {f | ∃ a ∈ powIdeal I s R, ∃ b ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (powIdeal J d) R, f = a * b} = _
  rw [hicl, powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton I h₁ s, spanIn_mul_spanIn_singleton_eq_spanIn_singleton_mul]

/-- Under the stalk equivalence, a principal equation can be read either in
the local ring or in its realization as a subalgebra of the function field. -/
theorem model_ideal_eq_span_iff {X : Scheme.{u}} [IsIntegral X] (M : FunctionFieldModel X k K)
    (I : X.IdealSheafData) (x : X) (g : X.presheaf.stalk x) :
    M.idealOfSheaf I (M.stalkSubalgebra x) =
      spanIn (M.stalkSubalgebra x) {((VarietyCharts.stalkEquiv M x) g : K)} ↔
    idealAt I x = Ideal.span {g} := by
  obtain ⟨U, hx⟩ := X.exists_affineOpens_mem x
  let R := M.stalkSubalgebra x
  let e := VarietyCharts.stalkEquiv M x
  let φ : X.presheaf.stalk x →+* R := e
  let ρ := φ.comp (X.presheaf.germ U.1 x hx).hom
  have model : M.idealOfSheaf I R =
      Subtype.val '' (Ideal.map φ (idealAt I x) : Set R) := by
    rw [VarietyCharts.idealOfSheaf_stalkSubalgebra M I U x hx,
      StrictNormalCrossings.idealAt_eq_map_germ I x U hx, Ideal.map_map]
    have key := BlowupModels.spanIn_image_eq_map_span R ρ (I.ideal U : Set Γ(X, U.1))
    rw [Ideal.span_eq] at key
    refine Eq.trans ?_ key
    apply congrArg (spanIn R)
    refine Set.image_congr fun a _ => ?_
    exact (VarietyCharts.stalkToField_germ M U.1 x hx a).symm
  have gen := BlowupModels.spanIn_image_eq_map_span R φ {g}
  rw [Set.image_singleton] at gen
  change M.idealOfSheaf I R = spanIn R {(φ g : K)} ↔ _
  rw [model, gen]
  constructor
  · intro h
    have eq : Ideal.map φ (idealAt I x) = Ideal.map φ (Ideal.span {g}) :=
      SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h)
    have back := congrArg (Ideal.comap φ) eq
    rwa [Ideal.comap_map_of_bijective φ e.bijective, Ideal.comap_map_of_bijective φ e.bijective] at back
  · intro h
    rw [h]

end PrincipalBlowupIdeals

open Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.BlowupCenterGenerators Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.NormalizedBlowupCharts Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.PrincipalBlowupIdeals in
theorem exists_regular_blowup_into_normalizedBlowup (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hBlowupChartPtIsNormalized : NormalizedBlowupResolution.BlowupChartPointIsNormalizedBlowupChartPoint k) (hCond : NormalizedBlowupResolution.ConductorContainsPow k)
    (hRed : NormalizedBlowupResolution.BlowupChartOfLocalRingDescendsToAffine k) (hBg : NormalizedBlowupResolution.PowMulIntegralClosurePowEqSpanAt k) (hMap : NormalizedBlowupResolution.IdealOfPushforwardEqSpanOnAffine k) (hIA : NormalizedBlowupResolution.IdealOfSheafEqSpanSectionsOnAffine k) {K : Type u} [Field K]
    [Algebra k K] {X₀ : Scheme.{u}} [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : FunctionFieldModel X₀ k K) (hNF : NormalizationFinite k)
    (I₀ e : X₀.IdealSheafData) (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hgen : genericPoint X₀ ∉ I₀.support) (he : (e.support : Set X₀) ⊆ I₀.support) (J : IdealSheaf k K)
    (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space) (hJ : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space J)
    (hPr : ∀ R' ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J, IsPrincipalAt (pullback M₀.space (M₀.idealOfSheaf I₀)) R')
    (hone : ∀ R ∈ (NormalizationModels.normalizationModel M₀ hNF).space, (1 : K) ∈ pullback M₀.space (M₀.idealOfSheaf I₀) R → (1 : K) ∈ J R)
    (Gm : Set X₀) (hGm : ∀ x ∈ Gm, IsRegularLocalRing (X₀.presheaf.stalk x) ∧
      M₀.stalkSubalgebra x ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J) :
    ∃ (a : X₀.IdealSheafData) (W : Scheme.{u}) (_ : IsIntegral W) (M' : FunctionFieldModel W k K) (π : W ⟶ X₀),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ a ≤ e ∧ (a.support : Set X₀) ⊆ I₀.support ∧
      (∀ w, M'.stalkSubalgebra w ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J) ∧ (∀ w, Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) ∧
      Gm ⊆ effectiveCartierLocus a := by
  have := M₀.qc
  have := M₀.ft
  have hN : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian M₀.s
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace M₀.s
  have hchG := exists_idealBoundedChart_mem M₀ hNF hIA hCond I₀ e hnr hgen he J hJ
  have hch : ∀ y : X₀, ∃ ch : AffineCoverChart M₀ J I₀, y ∈ (ch.U : X₀.Opens) := fun y =>
    let ⟨ch, h⟩ := hchG y; ⟨ch.toAffineCoverChart, h⟩
  obtain ⟨s, d, hd0, hu⟩ := exists_uniform_exponentBounds_idealBoundedChart M₀ hchG
  have hJb := isCoherentIdeal_powMulIntegralClosurePowIdeal hV hJ hch s d
  set a := (SectionSubalgebras.idealSheaf (NormalizationModels.normalizationModel M₀ hNF) hV hJb).map (NormalizationModels.normalizationMap X₀) with ha_def
  have h1 : ∀ y, y ∉ I₀.support → (1 : K) ∈ M₀.idealOfSheaf a (M₀.stalkSubalgebra y) := by
    intro y hy
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    rw [idealOfSheaf_map_normalizationMap_eq_spanIn hBg hMap hV hJb ch.toAffineCoverChart hs hyc]
    exact one_mem_spanIn_blowupCenterGenerators_of_not_mem_support hBg hV hnr hone ch.toAffineCoverChart s d hyc hy
  have hsupp : ∀ y ∈ a.support, y ∈ I₀.support := fun y hy =>
    by_contra fun hn => notMemSupportOfOneMemIdeal k K X₀ M₀ a y (h1 y hn) hy
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj a
  have hprop : IsProper (Desingularization.Blowup.blowup.proj a) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hle : a ≤ e := map_idealSheaf_normalizationMap_le hBg hMap hIA hV hJb hu
  have hsupp' : (a.support : Set X₀) ≠ Set.univ := fun h =>
    hgen (hsupp _ (by rw [← SetLike.mem_coe, h]; trivial))
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X₀ (Desingularization.Blowup.blowup a) (Desingularization.Blowup.blowup.proj a) a hf hsupp'
  have := hint
  have := hiso
  have hDU := modelPointDominatedUnique k
  have hPL := modelPointIsLocal k
  have hnbl : ∀ w, (BlowupModels.blowupModel M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0).stalkSubalgebra w ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J := by
    intro w
    obtain ⟨R, ⟨y, rfl⟩, j, hj, hj0, hT, -⟩ := BlowupModels.blowupModel_space_subset_blowup M₀ _ U0 hU0 hDU hPL a hf ⟨w, rfl⟩
    obtain ⟨ch, hyc, hs, hd⟩ := hu y
    exact mem_normalizedBlowup_of_mem_spec_adjoin_div hRed hBlowupChartPtIsNormalized hV hPr ch.toAffineCoverChart hs hd hd0 hyc (idealOfSheaf_map_normalizationMap_eq_spanIn hBg hMap hV hJb ch.toAffineCoverChart hs hyc) hj hj0 hT
  have hGm' : Gm ⊆ effectiveCartierLocus a := by
    intro x hx
    obtain ⟨hrx, hxn⟩ := hGm x hx
    obtain ⟨ch, hxc, hs, -⟩ := hu x
    have hic : IsIntegrallyClosed (M₀.stalkSubalgebra x) :=
      isIntegrallyClosed_of_regularModelPoint k K X₀ M₀ x ((stalkRegularNormalIffSubalgebra k K X₀ M₀ x).1.mp hrx)
    have hNor : IsNormal (M₀.stalkSubalgebra x) := NormalizationModels.mem_of_isIntegral_of_isIntegrallyClosed (NormalizationModels.isFractionSubalgebra_stalkSubalgebra M₀ x) hic
    have hnorm : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (M₀.stalkSubalgebra x) = M₀.stalkSubalgebra x :=
      le_antisymm (normalization_le_of_integrallyClosed le_rfl hNor) (le_normalization _)
    have hloc := modelPointIsLocal k K X₀ M₀ x
    obtain ⟨x', hx'⟩ := NormalizationModels.exists_normalizationModel_stalkSubalgebra_eq M₀ hNF (M₀.stalkSubalgebra x)
      ⟨M₀.stalkSubalgebra x, ⟨x, rfl⟩, by rw [hnorm]; exact hloc, NormalizedBlowupModels.dominates_refl _⟩
    have hfx : NormalizationModels.normalizationMap X₀ x' = x := by
      have h := NormalizationModels.dominates_normalizationModel_stalkSubalgebra M₀ hNF x'
      rw [hx'] at h
      exact (modelPointDominatedUnique k K X₀ M₀ (M₀.stalkSubalgebra x) x _ hloc (NormalizedBlowupModels.dominates_refl _) h).symm
    have hE := powMulIntegralClosurePowIdeal_eq_spanIn hBg hV ch.toAffineCoverChart s d x' (hfx ▸ hxc)
    rw [hx'] at hE
    have hRN : M₀.stalkSubalgebra x ∈ (NormalizationModels.normalizationModel M₀ hNF).space := ⟨x', hx'⟩
    obtain ⟨g₁, hg₁⟩ := hPr _ hxn
    obtain ⟨g₂, hg₂⟩ := ((StructuralProperties.normalizedBlowupProperties k).var hV hJ).2.2.1 _ hxn
    rw [(StructuralProperties.idealSheafProperties k).pull_self hV hJ hRN] at hg₂
    have hJp : powMulIntegralClosurePowIdeal M₀ I₀ J s d (M₀.stalkSubalgebra x) = spanIn (M₀.stalkSubalgebra x) {g₁ ^ s * g₂ ^ d} :=
      mulIdeal_powIdeal_integralClosureIdeal_eq_spanIn_singleton hNor _ _ hg₁ hg₂ s d
    set g := g₁ ^ s * g₂ ^ d
    have hgR : g ∈ M₀.stalkSubalgebra x := by
      have hgE : g ∈ spanIn (M₀.stalkSubalgebra x) (ch.toAffineCoverChart.blowupCenterGenerators s d) := by
        rw [← hE, hJp]; exact Submodule.subset_span rfl
      exact NormalizedBlowupModels.spanIn_subset ((blowupCenterGenerators_subset_sectionsSubalgebra ch.toAffineCoverChart hs).trans (SectionSubalgebras.sectionsSubalgebra_le_stalkSubalgebra M₀ hxc)) hgE
    have hst := (model_ideal_eq_span_iff M₀ a x ((VarietyCharts.stalkEquiv M₀ x).symm ⟨g, hgR⟩)).mp (by
      rw [RingEquiv.apply_symm_apply, idealOfSheaf_map_normalizationMap_eq_spanIn hBg hMap hV hJb ch.toAffineCoverChart hs hxc,
        ← hE, hJp])
    rw [StrictNormalCrossings.idealAt_eq_map_germ a x ch.U hxc] at hst
    obtain ⟨U', hU', f, hfa, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.exists_affineOpen_ideal_eq_span_singleton_of_stalk a x ch.U hxc _ hst
    refine ⟨U', f, hU', ?_, hfa⟩
    have : Nonempty (U' : X₀.Opens) := ⟨⟨x, hU'⟩⟩
    refine mem_nonZeroDivisors_of_ne_zero fun hf0 => ?_
    have hη' : genericPoint X₀ ∈ (U' : X₀.Opens) := SectionSubalgebras.genericPoint_mem_of_mem hU'
    have h1g := h1 (genericPoint X₀) hgen
    rw [hIA X₀ M₀ a U' hη' (genericPoint X₀) hη', hfa, hf0, Ideal.span_singleton_eq_bot.2 rfl] at h1g
    simp [spanIn] at h1g
  exact ⟨a, Desingularization.Blowup.blowup a, hint, BlowupModels.blowupModel M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0, Desingularization.Blowup.blowup.proj a,
    hf, hle, fun y hy => hsupp y hy, hnbl, BlowupModels.dominates_blowupModel_stalkSubalgebra M₀ _ U0 hU0, hGm'⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

end
