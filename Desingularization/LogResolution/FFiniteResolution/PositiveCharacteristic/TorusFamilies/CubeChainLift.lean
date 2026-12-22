module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialOverCubePoints
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SubstRename
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FlattenPowerSeries

@[expose] public section

section MonomialCubeCenter

section LogSubmersiveChains

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {α β : Type*}

theorem exists_list_forall₂ {P : α → β → Prop} : ∀ (l : List α), (∀ a ∈ l, ∃ b, P a b) →
    ∃ l' : List β, List.Forall₂ P l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨l', hl'⟩ := exists_list_forall₂ l (fun x hx => h x (by simp [hx]))
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

theorem exists_mem_left_of_forall₂ {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, by simp [ha], h⟩

theorem pairwise_of_forall₂ {P : α → β → Prop} {S : α → α → Prop} {S' : β → β → Prop} {l : List α}
    {l' : List β} (h : List.Forall₂ P l l') (hS : l.Pairwise S)
    (hT : ∀ a b a' b', P a a' → P b b' → S a b → S' a' b') : l'.Pairwise S' := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hab hrest ih =>
    rw [List.pairwise_cons] at hS ⊢
    refine ⟨fun b' hb' => ?_, ih hS.2⟩
    obtain ⟨b, hb, hbb⟩ := exists_mem_left_of_forall₂ hrest hb'
    exact hT _ _ _ _ hab hbb (hS.1 b hb)
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hle : R.map i ≤ R')
    (S : Set K) : spanIn R' (i '' spanIn R S) = spanIn R' (i '' S) := by
  apply le_antisymm
  · show ((Submodule.span R' (i '' spanIn R S) : Submodule R' K') : Set K') ⊆
      (Submodule.span R' (i '' S) : Set K')
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy =>
      have hr : i r ∈ R' := hle ⟨r, r.2, rfl⟩
      have : i (r • y) = (⟨i r, hr⟩ : R') • i y := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
      rw [this]
      exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem isUnitIn_of_isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (hx : x ∈ R)
    (h : IsUnitIn (R.map i) (i x)) : IsUnitIn R x := by
  obtain ⟨-, h0, hinv⟩ := h
  refine ⟨hx, fun hx0 => h0 (by simp [hx0]), ?_⟩
  rw [← map_inv₀] at hinv
  obtain ⟨y, hy, hyx⟩ := hinv
  have : y = x⁻¹ := (i : K →+* K').injective hyx
  exact this ▸ hy

theorem isUnitIn_of_dominates_map (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} {x : K} (hx : x ∈ R)
    (hdom : Dominates R' (R.map i)) (h : IsUnitIn R' (i x)) : IsUnitIn R x := by
  by_contra hn
  have hnon : i x ∈ nonUnitsIn (R.map i) := ⟨⟨x, hx, rfl⟩, fun h' => hn (isUnitIn_of_isUnitIn_map i hx h')⟩
  exact (hdom.2 hnon).2 h

theorem isLogSubmersive_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} {s : SeriesExpansion K} (h : π R = π' R) :
    IsLogSubmersive π R s ↔ IsLogSubmersive π' R s := by
  unfold IsLogSubmersive; rw [h]

theorem isLogRegular_of_isLogSubmersive {π : IdealSheaf k K} {R : Subalgebra k K} {s : SeriesExpansion K} (h : IsLogSubmersive π R s) : IsLogRegular π R := by
  obtain ⟨c, -⟩ := h; exact ⟨c⟩

theorem radius_eq_of_inducesFixingVariables {ι : Type} (i : K →ₐ[k] K') (v : ι → K') {p : LocalPresentation k K} {p' : LocalPresentation k K'} (h : InducesFixingVariables i v p p') :
    p'.T = i p.T := by
  obtain ⟨⟨_, _, ⟨_, hT⟩, _⟩, _⟩ := h
  simpa using hT
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts

end LogSubmersiveChains

section MonomialCubeCenter

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] (hVar : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) :
    IsOpenIn X X := ⟨le_rfl, fun _ hR => hVar.pt hX hR⟩

theorem exists_center_of_mem_monomialCube (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hIdealSheafProperties : IdealSheafProperties k) (hVar : VarietyProperties k) (A : LocalizedFrame k) {K' : Type u} [Field K']
    [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ)
    (hv : IsCubeVariables i v N) {R' : Subalgebra k K'} (hR' : R' ∈ monomialCube i A.F.X A.F.π v N) :
    ∃ R ∈ A.F.X, ∃ g, A.F.π R = spanIn R {g} ∧ g ∈ R ∧ g ≠ 0 ∧ Dominates R' (R.map i) ∧
      R' ∈ spec (cubeChartOfGenerator i R g v N) ∧ (∀ a, v a ∈ R') ∧ BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) ∧
      Dominates (R'.comap i) R ∧ pullbackIdeal i A.F.X A.F.π R' = spanIn R' {i g} := by
  obtain ⟨R, hR, hdom, hq, -, hloc, hdom2, hpull, hg, -⟩ :=
    hCen i ι v N A.F.X A.F.π hv A.F.var A.F.idl A.pp R' hR'
  obtain ⟨g, hgR⟩ := A.pp R hR
  obtain ⟨hqq, hva⟩ := hg g hgR
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenIn_self hVar A.F.var) A.F.idl hR
  refine ⟨R, hR, g, hgR, ?_, ?_, hdom, hqq ▸ hq, fun a => (hva a).1, hloc, hdom2, ?_⟩
  · apply hsub
    rw [hgR]
    exact Submodule.subset_span rfl
  · rintro rfl
    have hf : f ∈ A.F.π R := by
      rw [hT]; exact Submodule.subset_span hfT
    rw [hgR] at hf
    change f ∈ Submodule.span R {(0 : A.K)} at hf
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at hf
    exact hf0 hf
  · rw [hpull A.F.π, hgR, spanIn_image_spanIn i hdom.1, Set.image_singleton]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts

end MonomialCubeCenter

end MonomialCubeCenter

section Absorption

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AbsorptionOfCubeVariables
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_algHom_wordExpansion (l : List (LocalPresentation k K)) : ∃ τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (wordExpansion l).σ K, ∀ f, τ f = (wordExpansion l).τ f := by
  induction l with
  | nil =>
    refine ⟨IsScalarTower.toAlgHom (⊥ : Subfield k) K _, fun f => ?_⟩
    show (IsScalarTower.toAlgHom (⊥ : Subfield k) K (MvPowerSeries Empty K)) f = C f
    rw [IsScalarTower.toAlgHom_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  | cons p l ih =>
    obtain ⟨τ, h⟩ := ih
    exact ⟨(FlattenedPowerSeries.mapCoeffsFlatten p.τ).comp τ, fun f => by
      show FlattenedPowerSeries.mapCoeffsFlatten p.τ (τ f) = compExpansion p.τ (wordExpansion l).τ f
      rw [h, FlattenedPowerSeries.compExpansion_eq_mapCoeffsFlatten]⟩

theorem mapCoeffsFlatten_C {σ₁ σ₂ : Type} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ K) (c : K) :
    FlattenedPowerSeries.mapCoeffsFlatten (σ' := σ₂) τ₁ (C c) = rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) (τ₁ c) := by
  rw [← FlattenedPowerSeries.compExpansion_eq_mapCoeffsFlatten τ₁ (fun f => (C f : MvPowerSeries σ₂ K)) c]
  exact compExpansion_of_eq_C τ₁ _ c rfl

theorem compExpansion_C_mul_one_add_X {σ₁ σ₂ : Type} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f c : K)
    (s : σ₂) (h : τ₂ f = C c * (1 + X s)) :
    compExpansion τ₁ τ₂ f = rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) (τ₁ c) * (1 + X (Sum.inr s)) := by
  rw [FlattenedPowerSeries.compExpansion_eq_mapCoeffsFlatten, h, map_mul, map_add, map_one, FlattenedPowerSeries.mapCoeffsFlatten_X, mapCoeffsFlatten_C]

theorem subst_C_mul_one_add_X {σ₁ σ₂ : Type} {a : σ₁ → MvPowerSeries σ₂ K} (ha : HasSubst a) (c : K) (s : σ₁) :
    subst a (C c * (1 + X s) : MvPowerSeries σ₁ K) = C c * (1 + a s) := by
  rw [← substAlgHom_apply ha, map_mul, map_add, map_one, substAlgHom_apply, substAlgHom_apply, subst_X ha, subst_C]

theorem subst_rename_mapCoeffs (i : K →ₐ[k] K') {σ τ ρ ρ' : Type} (S : σ → τ) [Filter.TendstoCofinite S]
    (S₂ : ρ → ρ') [Filter.TendstoCofinite S₂]
    {a : σ → MvPowerSeries ρ K} {a' : τ → MvPowerSeries ρ' K'} (ha : HasSubst a) (ha' : HasSubst a')
    (h : ∀ s, a' (S s) = rename S₂ (mapCoeffs i (a s))) (F : MvPowerSeries σ K) :
    subst a' (rename S (mapCoeffs i F)) = rename S₂ (mapCoeffs i (subst a F)) := by
  rw [subst_rename S ha', mapCoeffs_eq_map, mapCoeffs_eq_map, map_subst ha, rename_eq_subst,
    subst_comp_subst_apply (ha.map _) (HasSubst.X_comp S₂)]
  congr 1
  funext s
  rw [h, mapCoeffs_eq_map, rename_eq_subst]

theorem hasCoeffsIn_bot_X {L : Type u} [Field L] [Algebra k L] {σ : Type} (s : σ) :
    HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) L) : Set L) (X s : MvPowerSeries σ L) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

theorem hasCoeffsIn_bot_rename_mapCoeffs (i : K →ₐ[k] K') {σ τ : Type} (S : σ ↪ τ) (F : MvPowerSeries σ K)
    (hF : HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) F ∧ constantCoeff F = 0) :
    HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') (rename S (mapCoeffs i F)) ∧ constantCoeff (rename S (mapCoeffs i F)) = 0 := by
  refine ⟨fun d => ?_, ?_⟩
  · by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
    · obtain ⟨d₀, rfl⟩ := hex
      rw [coeff_embDomain_rename, coeff_mapCoeffs]
      obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hF.1 d₀)
      exact Algebra.mem_bot.2 ⟨c, by rw [← hc]; exact (Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot i.toRingHom c).symm⟩
    · rw [coeff_rename_eq_zero_of_not_exists_embDomain _ _ _ hex]; exact Subalgebra.zero_mem _
  · rw [← coeff_zero_eq_constantCoeff_apply]
    have : (0 : τ →₀ ℕ) = Finsupp.embDomain S 0 := by simp
    rw [this, coeff_embDomain_rename, coeff_mapCoeffs, coeff_zero_eq_constantCoeff_apply, hF.2, map_zero]

theorem compExpansion_eq_subst_of_adjoin_eq_top (i : K →ₐ[k] K') (S₀ : Set K') (hS₀ : IntermediateField.adjoin k (Set.range i ∪ S₀) = ⊤)
    {σ₁ σ₂ σ₃ σ₁' σ₂' σ₃' : Type} (e₁ : σ₁ ↪ σ₁') (e₂ : σ₂ ↪ σ₂') (e₃ : σ₃ ↪ σ₃')
    (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (τ₃ : K → MvPowerSeries σ₃ K)
    (τ₁' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁' K') (τ₂' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₂' K')
    (τ₃' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₃' K')
    (h₁ : ∀ x, τ₁' (i x) = rename e₁ (mapCoeffs i (τ₁ x))) (h₂ : ∀ x, τ₂' (i x) = rename e₂ (mapCoeffs i (τ₂ x)))
    (h₃ : ∀ x, τ₃' (i x) = rename e₃ (mapCoeffs i (τ₃ x)))
    (φ : σ₃ → MvPowerSeries (σ₁ ⊕ σ₂) K) (φ' : σ₃' → MvPowerSeries (σ₁' ⊕ σ₂') K')
    (hφ : HasSubst φ) (hφ' : HasSubst φ')
    (hφφ : ∀ s, φ' (e₃ s) = rename (e₁.sumMap e₂) (mapCoeffs i (φ s)))
    (habs : ∀ x, compExpansion τ₁ τ₂ x = subst φ (τ₃ x))
    (hS : ∀ f ∈ S₀, compExpansion τ₁' τ₂' f = subst φ' (τ₃' f)) : ∀ f, compExpansion τ₁' τ₂' f = subst φ' (τ₃' f) := by
  let Ψ₁ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ₁' ⊕ σ₂') K' := (FlattenedPowerSeries.mapCoeffsFlatten τ₁').comp τ₂'
  let Ψ₂ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ₁' ⊕ σ₂') K' := ((substAlgHom hφ').restrictScalars (⊥ : Subfield k)).comp τ₃'
  have hΨ₁ : ∀ f, Ψ₁ f = compExpansion τ₁' τ₂' f := fun f => (FlattenedPowerSeries.compExpansion_eq_mapCoeffsFlatten τ₁' τ₂' f).symm
  have hΨ₂ : ∀ f, Ψ₂ f = subst φ' (τ₃' f) := fun f => by
    rw [← substAlgHom_apply hφ']; rfl
  have key : Ψ₁ = Ψ₂ := by
    refine PowerSeriesHomExtension.algHom_ext_of_range_algebraMap_subset (Set.range i ∪ S₀) Ψ₁ Ψ₂ hS₀ ?_
    rintro f (⟨x, rfl⟩ | hf)
    · rw [hΨ₁, hΨ₂, compExpansion_map_eq_rename_mapCoeffs i e₁ e₂ τ₁ τ₂ τ₁' τ₂' h₁ h₂ x, habs, h₃,
        subst_rename_mapCoeffs i e₃ (e₁.sumMap e₂) hφ hφ' hφφ]
    · rw [hΨ₁, hΨ₂]; exact hS f hf
  intro f
  rw [← hΨ₁, key, hΨ₂]
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem numVars_eq_of_inducesFixingVariables {i : K →ₐ[k] K'} {ι : Type} {v : ι → K'} {p : LocalPresentation k K} {p' : LocalPresentation k K'} (h : InducesFixingVariables i v p p') :
    p'.N = p.N := by
  obtain ⟨hq, -⟩ := h.1
  exact hq

theorem exists_expansion_map_eq_rename_mapCoeffs {i : K →ₐ[k] K'} {ι : Type} {v : ι → K'} {p : LocalPresentation k K} {p' : LocalPresentation k K'} (h : InducesFixingVariables i v p p') :
    ∃ hq : p'.N = p.N, ∀ x, p'.τ (i x) = rename (finCongr hq).symm.toEmbedding (mapCoeffs i (p.τ x)) := by
  obtain ⟨⟨hq, -, -, hqτ⟩, -⟩ := h
  refine ⟨hq, fun x => ?_⟩
  ext d
  obtain ⟨_, hd⟩ := hqτ ⟨x, Algebra.mem_top⟩ d
  have hd' := eq_embDomain_equivMapDomain_symm (finCongr hq).symm d
  rw [Equiv.symm_symm] at hd'
  conv_rhs => rw [hd']
  rw [coeff_embDomain_rename, coeff_mapCoeffs]
  exact hd

theorem rename_C {L : Type*} [CommSemiring L] {α β : Type} (e : α ↪ β) (r : L) :
    rename e (C r : MvPowerSeries α L) = C r := MvPowerSeries.rename_C _ r

theorem rename_congr {L : Type u} [Field L] {σ τ : Type} {f g : σ → τ} [Filter.TendstoCofinite f]
    [Filter.TendstoCofinite g] (h : f = g) (p : MvPowerSeries σ L) : rename f p = rename g p := by
  subst h; rfl

def wordVarsEquiv : (l : List (LocalPresentation k K)) → (l' : List (LocalPresentation k K')) →
    List.Forall₂ (fun (p : LocalPresentation k K) (p' : LocalPresentation k K') => p'.N = p.N) l l' → ((wordExpansion l).σ ≃ (wordExpansion l').σ)
  | [], [], _ => Equiv.refl Empty
  | _ :: l, _ :: l', h => Equiv.sumCongr (finCongr (List.forall₂_cons.1 h).1.symm) (wordVarsEquiv l l' (List.forall₂_cons.1 h).2)
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

variable (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K')

theorem wordExpansion_map_eq_rename_mapCoeffs {l : List (LocalPresentation k K)} {l' : List (LocalPresentation k K')} (hl : List.Forall₂ (InducesFixingVariables i v) l l') (x : K) :
    (wordExpansion l').τ (i x) = rename (wordVarsEquiv l l' (hl.imp fun _ _ h => numVars_eq_of_inducesFixingVariables h)).toEmbedding (mapCoeffs i ((wordExpansion l).τ x)) := by
  induction hl generalizing x with
  | nil =>
    rw [mapCoeffs_eq_map]
    show (C (i x) : MvPowerSeries (wordExpansion ([] : List (LocalPresentation k K'))).σ K') =
      rename _ (MvPowerSeries.map (i : K →+* K') (C x : MvPowerSeries (wordExpansion ([] : List (LocalPresentation k K))).σ K))
    rw [map_C]; exact (rename_C _ _).symm
  | @cons p p' l l' hpp hll ih =>
    obtain ⟨hq, hτ⟩ := exists_expansion_map_eq_rename_mapCoeffs hpp
    show compExpansion p'.τ (wordExpansion l').τ (i x) = _
    rw [compExpansion_map_eq_rename_mapCoeffs i (finCongr hq).symm.toEmbedding (wordVarsEquiv l l' (hll.imp fun _ _ h => numVars_eq_of_inducesFixingVariables h)).toEmbedding
      p.τ (wordExpansion l).τ p'.τ (wordExpansion l').τ hτ ih x]
    refine @rename_congr _ _ _ _ _ _ _ (Filter.TendstoCofinite.embedding _) ?_ _
    funext s
    cases s <;> rfl

theorem wordExpansion_cubeVariable_eq_C {l : List (LocalPresentation k K)} {l' : List (LocalPresentation k K')} (hl : List.Forall₂ (InducesFixingVariables i v) l l') (a : ι) :
    (wordExpansion l').τ (v a) = C (v a) := by
  induction hl with
  | nil => rfl
  | @cons p p' l l' hpp hll ih =>
    show compExpansion p'.τ (wordExpansion l').τ (v a) = _
    rw [compExpansion_of_eq_C p'.τ _ _ ih, hpp.2 a, MvPowerSeries.rename_C]; rfl

variable {j j' : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (tor : LocalPresentation k K)
  (tor' : LocalPresentation k K')

theorem torusExpansion_map_eq_rename_mapCoeffs (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (hN : tor.N = j) (hN' : tor'.N = j')
    (hτ : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ b : Fin tor.N, (1 + X b) ^ (-l (Fin.cast hN b)).toNat =
      C f * ∏ b : Fin tor.N, (1 + X b) ^ (l (Fin.cast hN b)).toNat)
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat) (x : K) :
    tor'.τ (i x) = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ x)) := by
  let Ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin tor'.N) K' :=
    ((rename (baseVarEmbedding σ hN hN') : MvPowerSeries (Fin tor.N) K' →ₐ[K'] _).restrictScalars (⊥ : Subfield k)).comp
      ((MvPowerSeries.mapAlgHom (i.restrictScalars (⊥ : Subfield k))).comp tor.τ)
  have hΨ : ∀ y, Ψ y = rename (baseVarEmbedding σ hN hN') (mapCoeffs i (tor.τ y)) := by
    intro y; rw [mapCoeffs_eq_map]; rfl
  have hhom : ∀ l, ∀ f ∈ G.pc l, tor'.τ (i f) = Ψ f := by
    intro l f hl
    rw [hΨ, expansion_map_of_mem_component i v G G' σ tor tor' hpc hN hN' hτ hτ' l f hl]
  have key := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced.eq_on_adjoin_of_eq_on_algebraMap (k := k) (⋃ l, (G.pc l : Set K))
    ((tor'.τ : K' →+* MvPowerSeries (Fin tor'.N) K').comp (i : K →+* K')) (Ψ : K →+* MvPowerSeries (Fin tor'.N) K')
    (fun c => hhom 0 _ (by rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one))
    (fun f hf => by
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hf
      exact hhom l f hl) x (by rw [adjoin_iUnion_component_eq_top G]; trivial)
  rw [← hΨ]
  exact key

def substitutionExtend {n n' : ℕ} (hN : n = j) (hN' : n' = j') {W W' Q : Type} {L : Type u} [Field L] (E₂ : W ≃ W')
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) : Fin n' ⊕ W' → MvPowerSeries Q L :=
  Sum.elim (fun b => Sum.elim (fun m => φE (Sum.inl (Fin.cast hN.symm m))) sp (cubeTorusVarEquiv σ hN' b))
    (fun s => φE (Sum.inr (E₂.symm s)))

theorem substitutionExtend_sumMap {n n' : ℕ} (hN : n = j) (hN' : n' = j') {W W' Q : Type} {L : Type u} [Field L] (E₂ : W ≃ W')
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) (w : Fin n ⊕ W) :
    substitutionExtend σ hN hN' E₂ φE sp ((baseVarEmbedding σ hN hN').sumMap E₂.toEmbedding w) = φE w := by
  cases w with
  | inl b =>
    show Sum.elim _ sp (cubeTorusVarEquiv σ hN' ((cubeTorusVarEquiv σ hN').symm (Sum.inl (finCongr hN b)))) = _
    rw [Equiv.apply_symm_apply]
    show φE (Sum.inl (Fin.cast hN.symm (Fin.cast hN b))) = _
    simp
  | inr s =>
    show φE (Sum.inr (E₂.symm (E₂ s))) = _
    rw [Equiv.symm_apply_apply]

theorem substitutionExtend_inl_symm_inr {n n' : ℕ} (hN : n = j) (hN' : n' = j') {W W' Q : Type} {L : Type u} [Field L] (E₂ : W ≃ W')
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) (a : ι) :
    substitutionExtend σ hN hN' E₂ φE sp (Sum.inl ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))) = sp a := by
  show Sum.elim _ sp (cubeTorusVarEquiv σ hN' ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))) = _
  rw [Equiv.apply_symm_apply]; rfl

theorem forall_substitutionExtend_of_forall {n n' : ℕ} (hN : n = j) (hN' : n' = j') {W W' Q : Type} {L : Type u} [Field L] (E₂ : W ≃ W')
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) (P : MvPowerSeries Q L → Prop)
    (h1 : ∀ w, P (φE w)) (h2 : ∀ a, P (sp a)) : ∀ w', P (substitutionExtend σ hN hN' E₂ φE sp w') := by
  rintro (b | s)
  · show P (Sum.elim _ sp (cubeTorusVarEquiv σ hN' b))
    cases cubeTorusVarEquiv σ hN' b with
    | inl m => exact h1 _
    | inr a => exact h2 a
  · exact h1 _
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def torusVariable {ι : Type} [Fintype ι] {j j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (tor' : LocalPresentation k K') (l' : List (LocalPresentation k K'))
    (hN' : tor'.N = j') (a : ι) : (wordExpansion (tor' :: l')).σ :=
  Sum.inl ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))

theorem substitutionExtend_torusVariable {ι : Type} [Fintype ι] {j j' n : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (tor' : LocalPresentation k K') (l' : List (LocalPresentation k K'))
    (hN : n = j) (hN' : tor'.N = j') {W Q : Type} {L : Type u} [Field L] (E₂ : W ≃ (wordExpansion l').σ)
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) (a : ι) :
    substitutionExtend σ hN hN' E₂ φE sp (torusVariable σ tor' l' hN' a) = sp a :=
  substitutionExtend_inl_symm_inr σ hN hN' E₂ φE sp a

theorem hasCoeffsIn_bot_and_constantCoeff_X {L : Type u} [Field L] [Algebra k L] {Q : Type} (a : Q) :
    HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) L) : Set L) (X a : MvPowerSeries Q L) ∧ constantCoeff (X a : MvPowerSeries Q L) = 0 :=
  ⟨hasCoeffsIn_bot_X a, by simp⟩

theorem hasCoeffsIn_bot_and_constantCoeff_X_add_X_add_X_mul_X {L : Type u} [Field L] [Algebra k L] {Q : Type} (a b : Q) :
    HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) L) : Set L) (X a + X b + X a * X b : MvPowerSeries Q L) ∧
      constantCoeff (X a + X b + X a * X b : MvPowerSeries Q L) = 0 := by
  refine ⟨(FlattenedPowerSeries.hasCoeffsIn_iff_mem_coeffSeries _ _).2 ?_, by simp⟩
  have ha := (FlattenedPowerSeries.hasCoeffsIn_iff_mem_coeffSeries _ _).1 (hasCoeffsIn_bot_X (k := k) (L := L) a)
  have hb := (FlattenedPowerSeries.hasCoeffsIn_iff_mem_coeffSeries _ _).1 (hasCoeffsIn_bot_X (k := k) (L := L) b)
  exact add_mem (add_mem ha hb) (mul_mem ha hb)

theorem absorption_of_isCubeVariables (i : K →ₐ[k] K') (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : TorusGrading k K j)
    (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (tor : LocalPresentation k K) (tor' : LocalPresentation k K') (hQ : IsCubeVariables i v N)
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) (htor : IsTorusPresentation G tor)
    (htor' : IsTorusPresentation G' tor') (l : List (LocalPresentation k K)) (l' : List (LocalPresentation k K')) :
    List.Forall₂ (InducesFixingVariables i v) l l' → (∀ p ∈ tor :: l, AbsorbsBySubstitution (tor :: l) p) →
      ∀ p' ∈ tor' :: l', AbsorbsBySubstitution (tor' :: l') p' := by
  intro hl habs p' hp'
  obtain ⟨-, -, hN, hτ⟩ := htor
  obtain ⟨-, -, hN', hτ'⟩ := htor'
  have := (wordExpansion (tor :: l)).fin
  have := (wordExpansion (tor' :: l')).fin
  obtain ⟨A', hA'⟩ := exists_algHom_wordExpansion (tor' :: l')
  obtain ⟨E₂, hE₂⟩ : ∃ E₂, E₂ = wordVarsEquiv l l' (hl.imp fun _ _ h => numVars_eq_of_inducesFixingVariables h) := ⟨_, rfl⟩
  obtain ⟨Ew, hEw⟩ : ∃ Ew : (wordExpansion (tor :: l)).σ ↪ (wordExpansion (tor' :: l')).σ,
      Ew = (baseVarEmbedding σ hN hN').sumMap E₂.toEmbedding := ⟨_, rfl⟩
  have hti := torusExpansion_map_eq_rename_mapCoeffs i v G G' σ tor tor' hpc hN hN' hτ hτ'
  have htv := expansion_cubeVariable_eq i v G G' σ tor' hpc hN' hτ'
  have hAi : ∀ x, A' (i x) = rename Ew (mapCoeffs i ((wordExpansion (tor :: l)).τ x)) := fun x => by
    rw [hA', hEw, hE₂]
    exact compExpansion_map_eq_rename_mapCoeffs i (baseVarEmbedding σ hN hN') _ tor.τ (wordExpansion l).τ tor'.τ (wordExpansion l').τ hti (wordExpansion_map_eq_rename_mapCoeffs i v hl) x
  have hAv : ∀ a, A' (v a) = C (v a) * (1 + X (torusVariable σ tor' l' hN' a)) :=
    fun a => by
      rw [hA']
      show compExpansion tor'.τ (wordExpansion l').τ (v a) = _
      rw [compExpansion_of_eq_C tor'.τ _ _ (wordExpansion_cubeVariable_eq_C i v hl a), htv a, map_mul, MvPowerSeries.rename_C, map_add, map_one, rename_X]; rfl
  have hAf : (wordExpansion (tor' :: l')).τ = ⇑A' := funext fun f => (hA' f).symm
  have hS₀ := hQ.2.2
  unfold AbsorbsBySubstitution
  rw [hAf]
  rcases List.mem_cons.1 hp' with hpt | hpl
  · rw [hpt]
    obtain ⟨⟨φ, hφc, hφ⟩, ⟨ψ, hψc, hψ⟩⟩ := habs tor (List.mem_cons_self ..)
    have hφs : HasSubst φ := hasSubst_of_constantCoeff_zero fun s => (hφc s).2
    have hψs : HasSubst ψ := hasSubst_of_constantCoeff_zero fun s => (hψc s).2
    obtain ⟨φ', hφ'⟩ : ∃ φ' : (wordExpansion (tor' :: l')).σ → MvPowerSeries ((wordExpansion (tor' :: l')).σ ⊕ Fin tor'.N) K',
        φ' = substitutionExtend σ hN hN' E₂ (fun w => rename (Ew.sumMap (baseVarEmbedding σ hN hN')) (mapCoeffs i (φ w)))
          (fun a => X (Sum.inl (torusVariable σ tor' l' hN' a)) + X (Sum.inr ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))) +
            X (Sum.inl (torusVariable σ tor' l' hN' a)) * X (Sum.inr ((cubeTorusVarEquiv σ hN').symm (Sum.inr a)))) :=
      ⟨_, rfl⟩
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : (wordExpansion (tor' :: l')).σ → MvPowerSeries (Fin tor'.N ⊕ (wordExpansion (tor' :: l')).σ) K',
        ψ' = substitutionExtend σ hN hN' E₂ (fun w => rename ((baseVarEmbedding σ hN hN').sumMap Ew) (mapCoeffs i (ψ w)))
          (fun a => X (Sum.inl ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))) + X (Sum.inr (torusVariable σ tor' l' hN' a)) +
            X (Sum.inl ((cubeTorusVarEquiv σ hN').symm (Sum.inr a))) * X (Sum.inr (torusVariable σ tor' l' hN' a))) :=
      ⟨_, rfl⟩
    have hφc' : ∀ w, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') (φ' w) ∧ constantCoeff (φ' w) = 0 := by
      rw [hφ']
      exact forall_substitutionExtend_of_forall σ hN hN' E₂ _ _ (fun F => HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') F ∧ constantCoeff F = 0) (fun w => hasCoeffsIn_bot_rename_mapCoeffs i _ _ (hφc w)) (fun a => hasCoeffsIn_bot_and_constantCoeff_X_add_X_add_X_mul_X _ _)
    have hψc' : ∀ w, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') (ψ' w) ∧ constantCoeff (ψ' w) = 0 := by
      rw [hψ']
      exact forall_substitutionExtend_of_forall σ hN hN' E₂ _ _ (fun F => HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') F ∧ constantCoeff F = 0) (fun w => hasCoeffsIn_bot_rename_mapCoeffs i _ _ (hψc w)) (fun a => hasCoeffsIn_bot_and_constantCoeff_X_add_X_add_X_mul_X _ _)
    have hφs' : HasSubst φ' := hasSubst_of_constantCoeff_zero fun s => (hφc' s).2
    have hψs' : HasSubst ψ' := hasSubst_of_constantCoeff_zero fun s => (hψc' s).2
    refine ⟨⟨φ', hφc', ?_⟩, ⟨ψ', hψc', ?_⟩⟩
    · refine compExpansion_eq_subst_of_adjoin_eq_top i (Set.range v) hS₀ Ew (baseVarEmbedding σ hN hN') Ew (wordExpansion (tor :: l)).τ tor.τ (wordExpansion (tor :: l)).τ A' tor'.τ A'
        hAi hti hAi φ φ' hφs hφs' (fun s => by rw [hφ', hEw]; exact substitutionExtend_sumMap σ hN hN' E₂ _ _ s) hφ ?_
      rintro _ ⟨a, rfl⟩
      rw [compExpansion_C_mul_one_add_X A' tor'.τ (v a) (v a) _ (htv a), hAv, subst_C_mul_one_add_X hφs', hφ', substitutionExtend_torusVariable, map_mul, MvPowerSeries.rename_C,
        map_add, map_one, rename_X]
      simp only [Function.Embedding.inl_apply]
      ring
    · refine compExpansion_eq_subst_of_adjoin_eq_top i (Set.range v) hS₀ (baseVarEmbedding σ hN hN') Ew Ew tor.τ (wordExpansion (tor :: l)).τ (wordExpansion (tor :: l)).τ tor'.τ A' A'
        hti hAi hAi ψ ψ' hψs hψs' (fun s => by rw [hψ', hEw]; exact substitutionExtend_sumMap σ hN hN' E₂ _ _ s) hψ ?_
      rintro _ ⟨a, rfl⟩
      rw [compExpansion_C_mul_one_add_X tor'.τ A' (v a) (v a) _ (hAv a), htv a, hAv, subst_C_mul_one_add_X hψs', hψ', substitutionExtend_torusVariable, map_mul,
        MvPowerSeries.rename_C, map_add, map_one, rename_X]
      simp only [Function.Embedding.inl_apply]
      ring
  · obtain ⟨p, hp, hpp⟩ := exists_mem_of_forall₂_of_mem_right hl hpl
    obtain ⟨hq, hτq⟩ := exists_expansion_map_eq_rename_mapCoeffs hpp
    obtain ⟨⟨φ, hφc, hφ⟩, ⟨ψ, hψc, hψ⟩⟩ := habs p (List.mem_cons_of_mem _ hp)
    have hφs : HasSubst φ := hasSubst_of_constantCoeff_zero fun s => (hφc s).2
    have hψs : HasSubst ψ := hasSubst_of_constantCoeff_zero fun s => (hψc s).2
    obtain ⟨φ', hφ'⟩ : ∃ φ' : (wordExpansion (tor' :: l')).σ → MvPowerSeries ((wordExpansion (tor' :: l')).σ ⊕ Fin p'.N) K',
        φ' = substitutionExtend σ hN hN' E₂ (fun w => rename (Ew.sumMap (finCongr hq).symm.toEmbedding) (mapCoeffs i (φ w)))
          (fun a => X (Sum.inl (torusVariable σ tor' l' hN' a))) := ⟨_, rfl⟩
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : (wordExpansion (tor' :: l')).σ → MvPowerSeries (Fin p'.N ⊕ (wordExpansion (tor' :: l')).σ) K',
        ψ' = substitutionExtend σ hN hN' E₂ (fun w => rename ((finCongr hq).symm.toEmbedding.sumMap Ew) (mapCoeffs i (ψ w)))
          (fun a => X (Sum.inr (torusVariable σ tor' l' hN' a))) := ⟨_, rfl⟩
    have hφc' : ∀ w, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') (φ' w) ∧ constantCoeff (φ' w) = 0 := by
      rw [hφ']
      exact forall_substitutionExtend_of_forall σ hN hN' E₂ _ _ (fun F => HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') F ∧ constantCoeff F = 0) (fun w => hasCoeffsIn_bot_rename_mapCoeffs i _ _ (hφc w)) (fun a => hasCoeffsIn_bot_and_constantCoeff_X _)
    have hψc' : ∀ w, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') (ψ' w) ∧ constantCoeff (ψ' w) = 0 := by
      rw [hψ']
      exact forall_substitutionExtend_of_forall σ hN hN' E₂ _ _ (fun F => HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') F ∧ constantCoeff F = 0) (fun w => hasCoeffsIn_bot_rename_mapCoeffs i _ _ (hψc w)) (fun a => hasCoeffsIn_bot_and_constantCoeff_X _)
    have hφs' : HasSubst φ' := hasSubst_of_constantCoeff_zero fun s => (hφc' s).2
    have hψs' : HasSubst ψ' := hasSubst_of_constantCoeff_zero fun s => (hψc' s).2
    refine ⟨⟨φ', hφc', ?_⟩, ⟨ψ', hψc', ?_⟩⟩
    · refine compExpansion_eq_subst_of_adjoin_eq_top i (Set.range v) hS₀ Ew (finCongr hq).symm.toEmbedding Ew (wordExpansion (tor :: l)).τ p.τ
        (wordExpansion (tor :: l)).τ A' p'.τ A' hAi hτq hAi φ φ' hφs hφs'
        (fun s => by rw [hφ', hEw]; exact substitutionExtend_sumMap σ hN hN' E₂ _ _ s) hφ ?_
      rintro _ ⟨a, rfl⟩
      rw [compExpansion_of_eq_C A' p'.τ (v a) (hpp.2 a), hAv, subst_C_mul_one_add_X hφs', hφ', substitutionExtend_torusVariable, map_mul, MvPowerSeries.rename_C,
        map_add, map_one, rename_X]
      rfl
    · refine compExpansion_eq_subst_of_adjoin_eq_top i (Set.range v) hS₀ (finCongr hq).symm.toEmbedding Ew Ew p.τ (wordExpansion (tor :: l)).τ
        (wordExpansion (tor :: l)).τ p'.τ A' A' hτq hAi hAi ψ ψ' hψs hψs'
        (fun s => by rw [hψ', hEw]; exact substitutionExtend_sumMap σ hN hN' E₂ _ _ s) hψ ?_
      rintro _ ⟨a, rfl⟩
      rw [compExpansion_C_mul_one_add_X p'.τ A' (v a) (v a) _ (hAv a), hpp.2 a, MvPowerSeries.rename_C, hAv, subst_C_mul_one_add_X hψs', hψ', substitutionExtend_torusVariable]
end

section

theorem exists_forall₂_of_forall₂_forall₂ {α β γ δ : Type*} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → δ → Prop} {T : δ → γ → Prop}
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

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AbsorptionOfCubeVariables

end Absorption

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeChainLifts_of_cubePointGoodOfGood (hLF : CubeFamilyLifts k) (hIC : InducedPresentationsCommute k) (hTC : CubeTorusCommutesInduced k) (hU : CubeLogSubmersiveOfLogSubmersive k)
    (hCen : ExistsUniqueCenterOfMemMonomialCube k) (hGood : CubePointGoodOfGood k) (hTor : TorusPresentationProperties k) (hChF : ChainProperties k) (hKeep : PreservationProperties k) (hBase : SubalgebraSpecProperties k)
    (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k) (hQM : MonomialOverCubePoints k) : CubeChainLifts k := by
  intro A K' _ _ i ι _ v N j' F' σ hv hX hπ hwt
  obtain ⟨tor', htor'⟩ := hTor.ex F'.G
  obtain ⟨M', hM'⟩ := exists_list_forall₂ A.c.M (hLF A i ι v N F' hv hX hπ)
  have hpt : ∀ R' ∈ F'.X, ∃ R ∈ A.F.X, ∃ g, A.F.π R = spanIn R {g} ∧ g ∈ R ∧ g ≠ 0 ∧
      Dominates R' (R.map i) ∧ R' ∈ spec (cubeChartOfGenerator i R g v N) ∧ (∀ a, v a ∈ R') ∧ BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) ∧
      Dominates (R'.comap i) R ∧ pullbackIdeal i A.F.X A.F.π R' = spanIn R' {i g} := fun R' hR' =>
    exists_center_of_mem_monomialCube hCen hIdealSheafProperties hVar A i ι v N hv (hX ▸ hR')
  have hlift : ∀ m' ∈ M', ∃ m ∈ A.c.M, ∀ R' ∈ F'.X, ∀ R ∈ A.F.X, BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) →
      Dominates (R'.comap i) R → ∀ q' ∈ m'.presentationsAt R', ∃ q ∈ m.presentationsAt R, InducesFixingVariables i v q q' := by
    intro m' hm'
    obtain ⟨m, hm, h⟩ := exists_mem_left_of_forall₂ hM' hm'
    refine ⟨m, hm, fun R' hR' R hR hloc hdom q' hq' => ?_⟩
    obtain ⟨q, hq, hI⟩ := (h.1 R' hR').1 q' hq'
    rw [hChF.at_dom m A.F.var hR hloc hdom] at hq
    exact ⟨q, hq, hI⟩
  refine ⟨{ tor := tor', isTor := htor', M := M', πst := ?_, rad := ?_, commT := ?_, blk := A.c.blk,
             blk_le := hM'.length_eq ▸ A.c.blk_le, comm := ?_, commB := ?_, abs := ?_, unit := ?_, rat := ?_ },
    hM'.imp (fun _ _ h => h.1)⟩
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := exists_mem_left_of_forall₂ hM' hm'
    exact h.2.1
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := exists_mem_left_of_forall₂ hM' hm'
    exact h.2.2
  · intro m' hm' R' hR' q' hq'
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, -, -, -, hdom, -, hvR, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    exact hTC i ι v N A.F.G F'.G σ R R' A.c.tor q tor' q' hv hwt A.c.isTor htor' hdom.1 hvR
      (A.c.commT m hm R hR q hq) hI
  · refine pairwise_of_forall₂ (List.forall₂_drop A.c.blk hM') A.c.comm (fun m₁ m₂ m₁' m₂' h₁ h₂ hS => ?_)
    intro R' hR' p' hp' q' hq'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨p, hp, hIp⟩ := (h₁.1 R' hR').1 p' hp'
    obtain ⟨q, hq, hIq⟩ := (h₂.1 R' hR').1 q' hq'
    rw [hChF.at_dom m₁ A.F.var hR hloc hdom2] at hp
    rw [hChF.at_dom m₂ A.F.var hR hloc hdom2] at hq
    exact hIC i ι v N R R' p q p' q' hv hdom.1 (hS R hR p hp q hq) hIp hIq
  · intro m₁' hm₁' m₂' hm₂' R' hR' p' hp' q' hq'
    obtain ⟨m₁, hm₁, h₁⟩ := exists_mem_left_of_forall₂ (List.forall₂_take A.c.blk hM') hm₁'
    obtain ⟨m₂, hm₂, h₂⟩ := exists_mem_left_of_forall₂ (List.forall₂_drop A.c.blk hM') hm₂'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨p, hp, hIp⟩ := (h₁.1 R' hR').1 p' hp'
    obtain ⟨q, hq, hIq⟩ := (h₂.1 R' hR').1 q' hq'
    rw [hChF.at_dom m₁ A.F.var hR hloc hdom2] at hp
    rw [hChF.at_dom m₂ A.F.var hR hloc hdom2] at hq
    exact hIC i ι v N R R' p q p' q' hv hdom.1 (A.c.commB m₁ hm₁ m₂ hm₂ R hR p hp q hq) hIp hIq
  · intro hb R' hR' l' hl'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨l, hl, hind⟩ := AbsorptionOfCubeVariables.exists_forall₂_of_forall₂_forall₂ (S := fun (m : PresentationFamily A.F.X) p => p ∈ m.presentationsAt R) (T := InducesFixingVariables i v)
      (fun m m' p' h hp' => by
        obtain ⟨p, hp, hI⟩ := (h.1 R' hR').1 p' hp'
        rw [hChF.at_dom m A.F.var hR hloc hdom2] at hp
        exact ⟨p, hp, hI⟩) (List.forall₂_take A.c.blk hM') hl'
    exact AbsorptionOfCubeVariables.absorption_of_isCubeVariables i ι v N A.F.G F'.G σ A.c.tor tor' hv hwt A.c.isTor htor' l l' hind (A.c.abs hb R hR l hl)
  · intro m' hm' R' hR' q' hq' hUq
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, hgR, hg, hg0, hdom, hspec, -, hloc, hdom2, hpull⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    have hqT : q.T ∈ R := (hChF.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hq⟩)).2.1
    have hUq0 : IsUnitIn R q.T := isUnitIn_of_dominates_map i hqT hdom (by rw [← radius_eq_of_inducesFixingVariables i v hI]; exact hUq)
    have hLS0 : IsLogSubmersive A.F.π R (wordExpansion [A.c.tor, q]) :=
      (isLogSubmersive_congr (hIdealSheafProperties.pull_self A.F.var A.F.idl hR)).1 (A.c.unit m hm R hR q hq hUq0)
    have hPtR : IsPoint R := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt A.F.var hR
      exact ⟨B, hB, hRB⟩
    have hπ' : pullback F'.X F'.π R' = F'.π R' := hIdealSheafProperties.pull_self F'.var F'.idl hR'
    have hπg : pullback F'.X F'.π R' = spanIn R' {i g} := by rw [hπ', hπ, hpull]
    have hGood' : IsLogRegular (pullback F'.X F'.π) R' :=
      hGood i ι v N R A.F.π g (pullback F'.X F'.π) hv hPtR hg hg0 hgR (isLogRegular_of_isLogSubmersive hLS0) R' hspec hdom hπg
    have hPt' : IsPoint R' := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt F'.var hR'
      exact ⟨B, hB, hRB⟩
    have hTorusPreserves : Preserves tor'.τ R' := hTor.keeps_sp htor' F'.inv R' hR'
    have hKq : Preserves q'.τ R' := by
      obtain ⟨l, rfl, hl'⟩ := (hChF.at_iff m' F'.var hR').1 hq'
      obtain ⟨-, -, halg, -⟩ := m'.chart l
      exact hKeep.kloc (m'.p l).τ (m'.p l).id0 (hKeep.kalg halg).1 (hBase.spec_iff.1 hl').2
    have hsub : F'.π R' ⊆ R' := (hIdealSheafProperties.at_pt (isOpenIn_self hVar F'.var) F'.idl hR').1
    have hKπ : Preserves tor'.τ (F'.π R') := (hTor.invIdl_iff htor' F'.inv F'.idl).1 F'.πinv R' hR'
    obtain ⟨m₀, -, hm₀⟩ := exists_mem_left_of_forall₂ hM' hm'
    have hst := hm₀.2.1 R' hR' q' hq'
    have hRad : ∀ f ∈ pullback F'.X F'.π R', HasCoeffsIn (radicalIn R' (pullback F'.X F'.π R')) (tor'.τ f) ∧
        HasCoeffsIn (radicalIn R' (pullback F'.X F'.π R')) (q'.τ f) := by
      intro f hf
      refine ⟨fun d => ?_, fun d => ?_⟩
      · rw [hπ'] at hf ⊢
        have h1 := hKπ f hf d
        exact ⟨hsub h1, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
      · have hsub' : pullback F'.X F'.π R' ⊆ R' := hπ' ▸ hsub
        exact hIcl.sub (hBase.pt hPt').2.1 hsub' (hst f hf d)
    exact hU i ι v N A.F.G F'.G σ R R' A.F.π (pullback F'.X F'.π) g A.c.tor q tor' q' hv hwt A.c.isTor
      htor' hI hPtR hg hg0 hgR hspec hdom hπg hGood' hTorusPreserves hKq hRad hLS0
  · intro m' hm' R' hR' q' hq' hUq
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, hgR, hg, hg0, hdom, hspec, -, hloc, hdom2, hpull⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    have hqT : q.T ∈ R := (hChF.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hq⟩)).2.1
    have hUq0 : IsUnitIn R q.T := isUnitIn_of_dominates_map i hqT hdom (by rw [← radius_eq_of_inducesFixingVariables i v hI]; exact hUq)
    have hself := hIdealSheafProperties.pull_self A.F.var A.F.idl hR
    have hLS0 : IsLogSubmersive A.F.π R (wordExpansion [A.c.tor, q]) := (isLogSubmersive_congr hself).1 (A.c.unit m hm R hR q hq hUq0)
    have hR0 : IsRationalAt A.F.π R q.τ := RationalScaling.isRationalAt_of_monomials_subset (A.c.rat m hm R hR q hq hUq0) fun x hx => by
      unfold monomials at hx ⊢; rw [hself]; exact hx
    have hPtR : IsPoint R := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt A.F.var hR
      exact ⟨B, hB, hRB⟩
    have hPt' : IsPoint R' := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt F'.var hR'
      exact ⟨B, hB, hRB⟩
    have hπg : pullback F'.X F'.π R' = spanIn R' {i g} := by rw [hIdealSheafProperties.pull_self F'.var F'.idl hR', hπ, hpull]
    obtain ⟨⟨hN, -, -, hco⟩, hfix⟩ := hI
    refine RationalScaling.isRationalAt_of_monomialOverCube i (fun f hf => hdom.1 ⟨f, hf, rfl⟩) q'.τ q'.id0 (finCongr hN) (one_mem R') (fun f d => ?_)
      (fun b => RationalScaling.ScalesRational.of_eq_C (hv.2.1.ne_zero b) (hfix b)) hR0
      (hQM i ι v N R A.F.π g _ hv hPtR hg hg0 hgR (isLogRegular_of_isLogSubmersive hLS0) R' hspec hPt' hdom hπg)
    obtain ⟨_, e⟩ := hco ⟨f, trivial⟩ d
    rw [one_pow, one_mul]; exact e
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
