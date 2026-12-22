module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.VarietyCharts
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DivisorOfMonomial
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionIndex
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section StarIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_radicalIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {m f : K} (hf : f ∈ radicalIn R {m}) : f ∈ radicalIn R' {m} := by
  obtain ⟨hf, n, hn⟩ := hf
  refine ⟨h hf, n, ?_⟩
  change f ^ n ∈ Submodule.span R' {m}
  change f ^ n ∈ Submodule.span R {m} at hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  exact Submodule.mem_span_singleton.2 ⟨⟨a, h a.2⟩, by rw [← ha, Subalgebra.smul_def, Subalgebra.smul_def]⟩

theorem monomials_subset_of_spanIn_eq {π : IdealSheaf k K} {R R' : Subalgebra k K} (h : R ≤ R') (hπ : π R' = spanIn R' (π R)) :
    monomials π R ⊆ monomials π R' := by
  rintro m ⟨hm, hm0, hrad⟩
  refine ⟨h hm, hm0, ?_⟩
  rw [hπ]
  intro x hx
  apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialPrincipalIdeals.spanIn_radicalIn_singleton_subset R' m
  exact Submodule.span_mono (fun y hy => mem_radicalIn_of_le h (hrad hy)) hx

theorem isOpenIn_self {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => VarietyProperties.exists_isAffineChart_mem_spec hW hR⟩

theorem isCoherentIdeal_pullback (hI : IdealSheafProperties k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hV : IsNormalSeparatedVariety V)
    (hO : LiesOver V X) (hπ : IsCoherentIdeal X π₀) : IsCoherentIdeal V (pullback X π₀) :=
  (hI.pull_idl hX (isOpenIn_self hV) hO hπ).1

theorem monomials_subset_of_le (hI : IdealSheafProperties k) {V : BirationalSpace k K} {π : IdealSheaf k K} (hV : IsNormalSeparatedVariety V) (hπ : IsCoherentIdeal V π)
    {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V) (h : R ≤ R') : monomials π R ⊆ monomials π R' :=
  monomials_subset_of_spanIn_eq h (hI.gen hV hπ hR hR' h)

theorem monomials_subset_of_dominates (hI : IdealSheafProperties k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hV : IsNormalSeparatedVariety V)
    (hO : LiesOver V X) {R S : Subalgebra k K} (hR : R ∈ V) (hS : IsLocalSubalgebra S) (hd : Dominates S R) :
    monomials (pullback X π₀) R ⊆ monomials (pullback X π₀) S := by
  apply monomials_subset_of_spanIn_eq hd.1
  rw [← hI.pull_pull hX hV hO hS ⟨R, hR, hd⟩, hI.pull_at hV hR hS hd]

theorem apply_subset_of_isCoherentIdeal (hI : IdealSheafProperties k) {V : BirationalSpace k K} {π : IdealSheaf k K} (hV : IsNormalSeparatedVariety V) (hπ : IsCoherentIdeal V π)
    {R : Subalgebra k K} (hR : R ∈ V) : π R ⊆ R :=
  (hI.at_pt (isOpenIn_self hV) hπ hR).1

theorem one_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) : (1 : K) ∈ monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨h hf, 1, Submodule.mem_span_singleton.2
    ⟨⟨f, h hf⟩, by rw [Subalgebra.smul_def]; simp⟩⟩⟩

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1 : K) ∈ S) (hS : S ⊆ R) :
    spanIn R S = spanIn R {1} := by
  show (Submodule.span R S : Set K) = (Submodule.span R ({1} : Set K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    exact Submodule.mem_span_singleton.2 ⟨⟨s, hS hs⟩, by rw [Subalgebra.smul_def]; simp⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 h1)

theorem starIdeal_eq_spanIn_one_of_not_le {V : BirationalSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ}
    (hR : ¬ R ≤ η) (h : π R ⊆ R) : starIdeal V π η w N R = spanIn R {1} := by
  unfold starIdeal
  apply spanIn_eq_spanIn_one_of_one_mem
  · exact ⟨one_mem_monomials h, fun h' => absurd h' hR⟩
  · intro m hm; exact hm.1.1

theorem one_mem_starIdeal_of_not_le {V : BirationalSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ}
    (hR : ¬ R ≤ η) (h : π R ⊆ R) : (1 : K) ∈ starIdeal V π η w N R := by
  rw [starIdeal_eq_spanIn_one_of_not_le hR h]; exact Submodule.subset_span rfl

theorem mem_of_le_of_mem (hVr : VarietyProperties k) {V W : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (hW : IsNormalSeparatedVariety W) {R ξ : Subalgebra k K}
    (hRV : R ∈ V) (hRW : R ∈ W) (hξ : ξ ∈ W) (h : R ≤ ξ) : ξ ∈ V :=
  ((hVr.gen hV hRV).1 ((hVr.gen hW hRW).2 ⟨hξ, h⟩)).1

theorem components_eq_of_forall_not_le_mem (hVr : VarietyProperties k) {V W : BirationalSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} (hV : IsNormalSeparatedVariety V)
    (hW : IsNormalSeparatedVariety W) (hoff : ∀ R ∈ V, ¬ R ≤ η → R ∈ W) (hRV : R ∈ V) (hRW : R ∈ W) (hR : ¬ R ≤ η) :
    components W π R = components V π R := by
  ext ξ; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨mem_of_le_of_mem hVr hV hW hRV hRW h1 h2, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨hoff ξ h1 (fun h => hR (h2.trans h)), h2, h3⟩

theorem isSimplicial_congr {V W : BirationalSpace k K} {π : IdealSheaf k K} {R : Subalgebra k K} (h : components W π R = components V π R) :
    IsSimplicial W π R ↔ IsSimplicial V π R := by
  unfold IsSimplicial monomialLattice tropicalization
  rw [h]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices

end StarIdeal

section StarSubdivisionCone

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices
universe u

def precomp {C D : Type*} (e : C ≃ D) : (D → ℤ) →+ (C → ℤ) where
  toFun l := l ∘ e
  map_zero' := rfl
  map_add' _ _ := rfl

theorem precomp_apply {C D : Type*} (e : C ≃ D) (l : D → ℤ) (x : C) : precomp e l x = l (e x) := rfl

theorem precomp_surjective {C D : Type*} (e : C ≃ D) : Function.Surjective (precomp e) :=
  fun l => ⟨l ∘ e.symm, by funext x; simp [precomp]⟩

theorem finiteIndex_comap_precomp_iff {C D : Type*} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) :
    (Λ.comap (precomp e)).FiniteIndex ↔ Λ.FiniteIndex := by
  constructor <;> intro h <;> constructor
  · have := h.index_ne_zero
    rwa [AddSubgroup.index_comap_of_surjective _ (precomp_surjective e)] at this
  · rw [AddSubgroup.index_comap_of_surjective _ (precomp_surjective e)]; exact h.index_ne_zero

def IsImageLattice {C C' : Type*} [Fintype C] (Λ : AddSubgroup (C → ℤ)) (Φ : C' → C → ℚ) (Λ' : AddSubgroup (C' → ℤ)) :
    Prop :=
  ∀ μ : C' → ℤ, μ ∈ Λ' ↔ ∃ l ∈ Λ, ∀ ξ, (μ ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ)

def IsStarSubdivisionCone {C C' : Type*} [DecidableEq C] (Φ : C' → C → ℚ) (o : C') (g : C' → C) (v : C → ℚ) : Prop :=
  Φ o = v ∧ (∀ ξ, ξ ≠ o → Φ ξ = Pi.single (g ξ) 1) ∧ (∀ ξ ξ', ξ ≠ o → ξ' ≠ o → g ξ = g ξ' → ξ = ξ') ∧
  (∀ j, 0 ≤ v j)

theorem isImageLattice_comap_precomp {C C' D D' : Type*} [Fintype C] [Fintype D] (σ : C ≃ D) (τ : C' ≃ D')
    {Λ : AddSubgroup (C → ℤ)} {Φ : C' → C → ℚ} {Λ' : AddSubgroup (C' → ℤ)} (h : IsImageLattice Λ Φ Λ') :
    IsImageLattice (Λ.comap (precomp σ)) (fun ξ j => Φ (τ.symm ξ) (σ.symm j)) (Λ'.comap (precomp τ)) := by
  intro μ
  rw [AddSubgroup.mem_comap, h]
  constructor
  · rintro ⟨l, hl, hμ⟩
    refine ⟨precomp σ.symm l, ?_, fun ξ => ?_⟩
    · rw [AddSubgroup.mem_comap]; convert hl; funext x; simp [precomp]
    · have := hμ (τ.symm ξ)
      rw [precomp_apply, Equiv.apply_symm_apply] at this
      rw [this]
      exact Fintype.sum_equiv σ _ _ (fun j => by simp [precomp])
  · rintro ⟨l, hl, hμ⟩
    refine ⟨precomp σ l, hl, fun ξ => ?_⟩
    have := hμ (τ ξ)
    rw [precomp_apply, this]
    simp only [Equiv.symm_apply_apply]
    exact (Fintype.sum_equiv σ _ _ (fun j => by simp [precomp])).symm

theorem finiteIndex_iff_of_isStarSubdivisionCone (h : StarSubdivisionFiniteIndexIff) (C C' : Type u) [Fintype C] [DecidableEq C] [Fintype C']
    (Λ : AddSubgroup (C → ℤ)) (Λ' : AddSubgroup (C' → ℤ)) (Φ : C' → C → ℚ) (o : C')
    (Λ₀ : AddSubgroup ({ξ // ξ ≠ o} → ℤ)) (g : C' → C) (v : C → ℚ)
    (h1 : IsImageLattice Λ Φ Λ') (h2 : IsStarSubdivisionCone Φ o g v) (h3 : IsImageLattice Λ (fun ξ => Φ ξ.1) Λ₀)
    (h4 : ∃ l ∈ Λ, (∀ ξ, ξ ≠ o → l (g ξ) = 0) ∧ ∑ j, v j * (l j : ℚ) ≠ 0) :
    Λ'.FiniteIndex ↔ Λ₀.FiniteIndex := by
  classical
  let σ := Fintype.equivFin C
  let τ := Fintype.equivFin C'
  let τ0 : {ξ // ξ ≠ o} ≃ {ξ : Fin (Fintype.card C') // ξ ≠ τ o} :=
    τ.subtypeEquiv (fun ξ => by simp [τ.injective.ne_iff])
  have key := h (Fin (Fintype.card C)) (Fin (Fintype.card C')) (Λ.comap (precomp σ)) (Λ'.comap (precomp τ))
    (fun ξ j => Φ (τ.symm ξ) (σ.symm j)) (τ o) (Λ₀.comap (precomp τ0)) (fun ξ => σ (g (τ.symm ξ)))
    (fun j => v (σ.symm j)) (isImageLattice_comap_precomp σ τ h1) ?_ (isImageLattice_comap_precomp σ τ0 h3) ?_
  · rw [finiteIndex_comap_precomp_iff, finiteIndex_comap_precomp_iff] at key; exact key
  · obtain ⟨ho, hs, hinj, hv⟩ := h2
    refine ⟨?_, fun ξ hξ => ?_, fun ξ ξ' hξ hξ' he => ?_, fun j => hv _⟩
    · funext j; simp [ho]
    · have hne : τ.symm ξ ≠ o := by intro h'; apply hξ; rw [← h']; simp
      funext j
      show Φ (τ.symm ξ) (σ.symm j) = (Pi.single (σ (g (τ.symm ξ))) (1 : ℚ) : Fin (Fintype.card C) → ℚ) j
      rw [hs _ hne]
      simp only [Pi.single_apply, Equiv.symm_apply_eq]
    · have hne : τ.symm ξ ≠ o := by intro h'; apply hξ; rw [← h']; simp
      have hne' : τ.symm ξ' ≠ o := by intro h'; apply hξ'; rw [← h']; simp
      have := hinj _ _ hne hne' (σ.injective he)
      simpa using this
  · obtain ⟨l, hl, hz, hs⟩ := h4
    refine ⟨precomp σ.symm l, ?_, fun ξ hξ => ?_, ?_⟩
    · rw [AddSubgroup.mem_comap]; convert hl; funext x; simp [precomp]
    · have hne : τ.symm ξ ≠ o := by intro h'; apply hξ; rw [← h']; simp
      simp [precomp, hz _ hne]
    · convert hs using 1
      exact (Fintype.sum_equiv σ _ _ (fun j => by simp [precomp])).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices

end StarSubdivisionCone

section ImageLatticeClosure

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

def intCastPiAddHom (C' : Type*) : (C' → ℤ) →+ (C' → ℚ) where
  toFun μ ξ := (μ ξ : ℚ)
  map_zero' := by funext; simp
  map_add' _ _ := by funext; simp

def mulVecAddHom {C C' : Type*} [Fintype C] (Φ : C' → C → ℚ) : (C → ℤ) →+ (C' → ℚ) where
  toFun l ξ := ∑ j, Φ ξ j * (l j : ℚ)
  map_zero' := by funext; simp
  map_add' _ _ := by funext; simp [mul_add, Finset.sum_add_distrib]

theorem intCastPiAddHom_injective (C' : Type*) : Function.Injective (intCastPiAddHom C') := by
  intro a b h
  funext ξ
  have h' := congrFun h ξ
  simpa [intCastPiAddHom] using h'

theorem isImageLattice_closure_of_gens {C C' α : Type*} [Fintype C] {Φ : C' → C → ℚ} {M M' : Set α} {f : α → C → ℤ}
    {f' : α → C' → ℤ} (h1 : ∀ m ∈ M, m ∈ M' ∧ mulVecAddHom Φ (f m) = intCastPiAddHom C' (f' m))
    (h2 : ∀ m' ∈ M', ∃ m₁ ∈ M, ∃ m₂ ∈ M, f' m' = f' m₁ - f' m₂) :
    IsImageLattice (AddSubgroup.closure (f '' M)) Φ (AddSubgroup.closure (f' '' M')) := by
  have heq : (AddSubgroup.closure (f' '' M')).map (intCastPiAddHom C') =
      (AddSubgroup.closure (f '' M)).map (mulVecAddHom Φ) := by
    rw [AddMonoidHom.map_closure, AddMonoidHom.map_closure]
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨m', hm', rfl⟩, rfl⟩
      obtain ⟨m₁, h₁, m₂, h₂, he⟩ := h2 m' hm'
      rw [he, map_sub, ← (h1 m₁ h₁).2, ← (h1 m₂ h₂).2]
      exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨f m₁, ⟨m₁, h₁, rfl⟩, rfl⟩)
        (AddSubgroup.subset_closure ⟨f m₂, ⟨m₂, h₂, rfl⟩, rfl⟩)
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      rw [(h1 m hm).2]
      exact AddSubgroup.subset_closure ⟨f' m, ⟨m, (h1 m hm).1, rfl⟩, rfl⟩
  intro μ
  constructor
  · intro hμ
    have hx : intCastPiAddHom C' μ ∈ (AddSubgroup.closure (f '' M)).map (mulVecAddHom Φ) :=
      heq ▸ AddSubgroup.mem_map_of_mem _ hμ
    obtain ⟨l, hl, he⟩ := AddSubgroup.mem_map.1 hx
    exact ⟨l, hl, fun ξ => (congrFun he ξ).symm⟩
  · rintro ⟨l, hl, he⟩
    have hx : intCastPiAddHom C' μ ∈ (AddSubgroup.closure (f' '' M')).map (intCastPiAddHom C') := by
      rw [heq]; exact AddSubgroup.mem_map.2 ⟨l, hl, funext fun ξ => (he ξ).symm⟩
    obtain ⟨μ', hμ', he'⟩ := AddSubgroup.mem_map.1 hx
    rwa [intCastPiAddHom_injective C' he'] at hμ'

theorem map_precomp_eq_comap_precomp_symm {C D : Type*} (e : C ≃ D) (Λ : AddSubgroup (D → ℤ)) :
    Λ.map (precomp e) = Λ.comap (precomp e.symm) := by
  ext μ
  rw [AddSubgroup.mem_map, AddSubgroup.mem_comap]
  constructor
  · rintro ⟨l, hl, rfl⟩; convert hl; funext x; simp [precomp]
  · intro h; exact ⟨precomp e.symm μ, h, by funext x; simp [precomp]⟩

theorem finiteIndex_map_precomp_iff {C D : Type*} (e : C ≃ D) (Λ : AddSubgroup (D → ℤ)) :
    (Λ.map (precomp e)).FiniteIndex ↔ Λ.FiniteIndex := by
  rw [map_precomp_eq_comap_precomp_symm]; exact finiteIndex_comap_precomp_iff e.symm Λ

theorem sum_ite_mem_eq_finsum {α : Type*} {S T : Set α} [Fintype T] [DecidablePred (· ∈ S)] (hST : S ⊆ T) (F : α → ℚ) :
    ∑ j : T, (if j.1 ∈ S then F j.1 else 0) = ∑ᶠ i : S, F i.1 := by
  have hS : S.Finite := (Set.toFinite T).subset hST
  have : Fintype S := hS.fintype
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun j hj => ⟨j.1, (Finset.mem_filter.1 hj).2⟩) (fun i _ => ⟨i.1, hST i.2⟩)
    (fun _ _ => Finset.mem_univ _) (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPoint_of_mem {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := VarietyProperties.exists_isAffineChart_mem_spec hW hR
  exact ⟨A, hA, hRA⟩

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {u : K} (hu : IsUnitIn R u) : IsUnitIn R' u :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

section
variable {π : IdealSheaf k K} {ξ : Subalgebra k K}

theorem ord_mul_of_isUnitIn_left (hL : LocalToricProperties k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {u : K} (hu : IsUnitIn ξ u) (x : K) :
    ord π ξ (u * x) = ord π ξ x := (hL.ordF K π ξ hp hc).2 u hu x

theorem ord_div (hL : LocalToricProperties k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ∈ monomials π ξ)
    (hm' : m' ∈ monomials π ξ) : ord π ξ (m / m') = ord π ξ m - ord π ξ m' :=
  ((hL.ordF K π ξ hp hc).1 m hm m' hm').2.1

theorem ord_nonneg (hL : LocalToricProperties k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ monomials π ξ) :
    0 ≤ ord π ξ m := ((hL.ordF K π ξ hp hc).1 m hm m hm).2.2.1

theorem ord_eq_zero_iff_isUnitIn (hL : LocalToricProperties k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ monomials π ξ) :
    ord π ξ m = 0 ↔ IsUnitIn ξ m := ((hL.ordF K π ξ hp hc).1 m hm m hm).2.2.2

theorem ord_eq_of_isUnitIn_div (hL : LocalToricProperties k) (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ≠ 0)
    (hu : IsUnitIn ξ (m' / m)) : ord π ξ m' = ord π ξ m := by
  have hx : m' = m' / m * m := by field_simp
  rw [hx, ord_mul_of_isUnitIn_left hL hp hc hu]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices

end ImageLatticeClosure

section SimplicialAfterInsertion

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isSimplicial_of_dominates_of_components_eq_insert (hB : SubalgebraSpecProperties k) (hVr : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hR : StarSubdivisionFiniteIndexIff)
    {X V W : BirationalSpace k K} {π₀ : IdealSheaf k K} {η : Subalgebra k K} {c : ℕ}
    (hG : IsGoodOver X π₀ V) (hGW : IsGoodOver X π₀ W) (hoff : ∀ R ∈ V, ¬ R ≤ η → R ∈ W)
    {R R' ρ ζ : Subalgebra k K} (hRV : R ∈ V) (hR'W : R' ∈ W) (hd : Dominates R' R)
    (hρV : ρ ∈ V) (hRρ : R ≤ ρ) (hρη : ¬ ρ ≤ η)
    (hηρ : ¬ components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) (hRη : R ≤ η)
    (hc : 0 < c) (hζ : ζ ∉ V) (hcomps : components W (pullback X π₀) R' = insert ζ (components V (pullback X π₀) ρ))
    (hord : ∀ m ∈ monomials (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ζ m : ℚ) = weightedOrder V (pullback X π₀) η (fun _ => 1) m)
    (hmono : ∀ m' ∈ monomials (pullback X π₀) R', ∃ m₁ ∈ monomials (pullback X π₀) R, ∃ m₂ ∈ monomials (pullback X π₀) R,
      IsUnitIn R' (m' * m₂ / m₁))
    (hsimp : IsSimplicial W (pullback X π₀) ρ) : IsSimplicial W (pullback X π₀) R' := by
  classical
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ₀ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  have hVX : LiesOver V X := hG.2.2.2.1
  have hW : IsNormalSeparatedVariety W := hGW.2.2.1
  have hWX : LiesOver W X := hGW.2.2.2.1
  have hfC := hL.fin K X π₀ V hG R hRV
  have hfC' := hL.fin K X π₀ W hGW R' hR'W
  obtain ⟨⟨mρ, hmρ, -, hmρz⟩, hgen⟩ := hL.gen K X π₀ V hG R hRV ρ hρV hRρ
  set π := pullback X π₀ with hπdef
  letI : Fintype (components V π R) := hfC.fintype
  letI : Fintype (components W π R') := hfC'.fintype
  have hπV : IsCoherentIdeal V π := isCoherentIdeal_pullback hI hX hV hVX hπ₀
  have hπW : IsCoherentIdeal W π := isCoherentIdeal_pullback hI hX hW hWX hπ₀
  have hR'loc : IsLocalSubalgebra R' := VarietyProperties.isLocalSubalgebra_of_mem hB hW hR'W
  have hmRR' : monomials π R ⊆ monomials π R' := monomials_subset_of_dominates hI hX hV hVX hRV hR'loc hd
  have hρW : ρ ∈ W := hoff ρ hρV hρη
  have hρeq : components W π ρ = components V π ρ := components_eq_of_forall_not_le_mem hVr hV hW hoff hρV hρW hρη
  have compsρR : components V π ρ ⊆ components V π R := fun x hx => ⟨hx.1, hRρ.trans hx.2.1, hx.2.2⟩
  have hηR : components V π η ⊆ components V π R := fun x hx => ⟨hx.1, hRη.trans hx.2.1, hx.2.2⟩
  obtain ⟨j, hjη, hjρ⟩ := Set.not_subset.1 hηρ
  have hjR : j ∈ components V π R := hηR hjη
  let o : components W π R' := ⟨ζ, by rw [hcomps]; exact Set.mem_insert _ _⟩
  have memρ : ∀ ξ : components W π R', ξ ≠ o → ξ.1 ∈ components V π ρ := by
    intro ξ hne
    have h : ξ.1 ∈ insert ζ (components V π ρ) := by rw [← hcomps]; exact ξ.2
    rcases h with h | h
    · exact absurd (Subtype.ext h) hne
    · exact h
  let g : components W π R' → components V π R := fun ξ =>
    if h : ξ.1 ∈ components V π ρ then ⟨ξ.1, compsρR h⟩ else ⟨j, hjR⟩
  have hg : ∀ ξ, ξ ≠ o → (g ξ).1 = ξ.1 := fun ξ hne => by simp [g, memρ ξ hne]
  let v : components V π R → ℚ := fun x => if x.1 ∈ components V π η then 1 / c else 0
  let Φ : components W π R' → components V π R → ℚ := fun ξ => if ξ = o then v else Pi.single (g ξ) 1
  have hv0 : ∀ x, 0 ≤ v x := fun x => by simp only [v]; split_ifs <;> positivity
  have hmx' : ∀ x ∈ components W π R', monomials π R ⊆ monomials π x := fun x hx =>
    hmRR'.trans (monomials_subset_of_le hI hW hπW hR'W hx.1 hx.2.1)
  have hmx : ∀ x ∈ components V π R, monomials π R ⊆ monomials π x := fun x hx => monomials_subset_of_le hI hV hπV hRV hx.1 hx.2.1
  have h1 : IsImageLattice (monomialLattice V π R) Φ (monomialLattice W π R') := by
    show IsImageLattice (AddSubgroup.closure (tropicalization V π R '' monomials π R)) Φ
      (AddSubgroup.closure (tropicalization W π R' '' monomials π R'))
    apply isImageLattice_closure_of_gens
    · intro m hm
      refine ⟨hmRR' hm, funext fun ξ => ?_⟩
      show ∑ x, Φ ξ x * (ord π x.1 m : ℚ) = (ord π ξ.1 m : ℚ)
      by_cases hξ : ξ = o
      · have hΦ : Φ ξ = v := if_pos hξ
        rw [hΦ, hξ]
        show ∑ x, v x * (ord π x.1 m : ℚ) = (ord π ζ m : ℚ)
        have hfη : (components V π η).Finite := hfC.subset hηR
        letI : Fintype (components V π η) := hfη.fintype
        have e1 : ∑ x, v x * (ord π x.1 m : ℚ) =
            ∑ x : components V π R, (if x.1 ∈ components V π η then (1 * (ord π x.1 m : ℚ)) / c else 0) :=
          Finset.sum_congr rfl (fun x _ => by simp only [v]; split_ifs <;> ring)
        rw [e1, sum_ite_mem_eq_finsum hηR (fun a => (1 * (ord π a m : ℚ)) / c), finsum_eq_sum_of_fintype, ← Finset.sum_div]
        have e2 : weightedOrder V π η (fun _ => 1) m = ∑ i : components V π η, 1 * (ord π i.1 m : ℚ) := by
          rw [weightedOrder, finsum_eq_sum_of_fintype]
        rw [← e2, ← hord m hm]
        have : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
        field_simp
      · have hΦ : Φ ξ = Pi.single (g ξ) 1 := if_neg hξ
        rw [hΦ]
        simp [Pi.single_apply, hg ξ hξ]
    · intro m' hm'
      obtain ⟨m₁, h₁, m₂, h₂, hu⟩ := hmono m' hm'
      refine ⟨m₁, h₁, m₂, h₂, funext fun ξ => ?_⟩
      show ord π ξ.1 m' = ord π ξ.1 m₁ - ord π ξ.1 m₂
      have hx : ξ.1 ∈ components W π R' := ξ.2
      have hp : IsPoint ξ.1 := isPoint_of_mem hW hx.1
      have h1x := hmx' _ hx h₁
      have h2x := hmx' _ hx h₂
      rw [← ord_div hL hp hx.2.2 h1x h2x]
      apply ord_eq_of_isUnitIn_div hL hp hx.2.2 (div_ne_zero h1x.2.1 h2x.2.1)
      have : m' / (m₁ / m₂) = m' * m₂ / m₁ := by
        have := h1x.2.1; have := h2x.2.1; field_simp
      rw [this]; exact isUnitIn_of_le hx.2.1 hu
  have h2 : IsStarSubdivisionCone Φ o g v := by
    refine ⟨if_pos rfl, fun ξ hξ => if_neg hξ, fun ξ ξ₂ hξ hξ₂ he => ?_, hv0⟩
    apply Subtype.ext; rw [← hg ξ hξ, ← hg ξ₂ hξ₂, he]
  let e : {ξ : components W π R' // ξ ≠ o} ≃ components W π ρ :=
    { toFun := fun ξ => ⟨ξ.1.1, by rw [hρeq]; exact memρ ξ.1 ξ.2⟩
      invFun := fun x => ⟨⟨x.1, by
          rw [hcomps]; exact Or.inr (by rw [← hρeq]; exact x.2)⟩, fun h => hζ (by
          have h2 : x.1 = ζ := congrArg Subtype.val h
          rw [← h2]; exact (show x.1 ∈ components V π ρ by rw [← hρeq]; exact x.2).1)⟩
      left_inv := fun ξ => rfl
      right_inv := fun x => rfl }
  have h3 : IsImageLattice (monomialLattice V π R) (fun ξ : {ξ : components W π R' // ξ ≠ o} => Φ ξ.1) ((monomialLattice W π ρ).map (precomp e)) := by
    have hmap : (monomialLattice W π ρ).map (precomp e) =
        AddSubgroup.closure ((fun m => precomp e (tropicalization W π ρ m)) '' monomials π ρ) := by
      show (AddSubgroup.closure (tropicalization W π ρ '' monomials π ρ)).map (precomp e) = _
      rw [AddMonoidHom.map_closure, Set.image_image]
    rw [hmap]
    show IsImageLattice (AddSubgroup.closure (tropicalization V π R '' monomials π R)) _ _
    apply isImageLattice_closure_of_gens
    · intro m hm
      refine ⟨monomials_subset_of_le hI hV hπV hRV hρV hRρ hm, funext fun ξ => ?_⟩
      show ∑ x, Φ ξ.1 x * (ord π x.1 m : ℚ) = (ord π ξ.1.1 m : ℚ)
      have hΦ : Φ ξ.1 = Pi.single (g ξ.1) 1 := if_neg ξ.2
      rw [hΦ]
      simp [Pi.single_apply, hg ξ.1 ξ.2]
    · intro m' hm'
      obtain ⟨m, hm, hu⟩ := hgen m' hm'
      refine ⟨m, hm, 1, one_mem_monomials (apply_subset_of_isCoherentIdeal hI hV hπV hRV), funext fun ξ => ?_⟩
      show ord π ξ.1.1 m' = ord π ξ.1.1 m - ord π ξ.1.1 1
      have hx : ξ.1.1 ∈ components V π ρ := memρ ξ.1 ξ.2
      have hp := isPoint_of_mem hV hx.1
      have h1m : (1 : K) ∈ monomials π ξ.1.1 := one_mem_monomials (apply_subset_of_isCoherentIdeal hI hV hπV hx.1)
      have h10 : ord π ξ.1.1 1 = 0 := (ord_eq_zero_iff_isUnitIn hL hp hx.2.2 h1m).2
        ⟨ξ.1.1.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.1.1.one_mem⟩
      rw [h10, sub_zero]
      exact ord_eq_of_isUnitIn_div hL hp hx.2.2 hm.2.1 (isUnitIn_of_le hx.2.1 hu)
  have h4 : ∃ l ∈ monomialLattice V π R, (∀ ξ, ξ ≠ o → l (g ξ) = 0) ∧ ∑ x, v x * (l x : ℚ) ≠ 0 := by
    refine ⟨tropicalization V π R mρ, AddSubgroup.subset_closure ⟨mρ, hmρ, rfl⟩, fun ξ hξ => ?_, ?_⟩
    · show ord π (g ξ).1 mρ = 0
      rw [hg ξ hξ]; exact (hmρz ξ.1 (compsρR (memρ ξ hξ))).1 (memρ ξ hξ).2.1
    · apply ne_of_gt
      apply Finset.sum_pos'
      · intro x _
        apply mul_nonneg (hv0 x)
        exact_mod_cast ord_nonneg hL (isPoint_of_mem hV x.2.1) x.2.2.2 (hmx _ x.2 hmρ)
      · refine ⟨⟨j, hjR⟩, Finset.mem_univ _, ?_⟩
        show 0 < v ⟨j, hjR⟩ * (ord π j mρ : ℚ)
        have hv : v ⟨j, hjR⟩ = 1 / c := if_pos hjη
        have hne : ord π j mρ ≠ 0 := fun h0 => hjρ ⟨hjη.1, (hmρz j hjR).2 h0, hjη.2.2⟩
        have hnn := ord_nonneg hL (isPoint_of_mem hV hjR.1) hjR.2.2 (hmx _ hjR hmρ)
        rw [hv]
        apply mul_pos (by positivity)
        exact_mod_cast lt_of_le_of_ne hnn (Ne.symm hne)
  have key := finiteIndex_iff_of_isStarSubdivisionCone hR _ _ (monomialLattice V π R) (monomialLattice W π R') Φ o ((monomialLattice W π ρ).map (precomp e)) g v h1 h2 h3 h4
  exact key.2 ((finiteIndex_map_precomp_iff e _).2 hsimp)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices

end SimplicialAfterInsertion

section StarSubdivisionSimpliciality

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace ImageLattices
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem finiteIndex_of_subsingleton {C : Type*} [Subsingleton C] (Λ : AddSubgroup (C → ℤ))
    (h : ∀ ξ, ∃ l ∈ Λ, l ξ = 1) : Λ.FiniteIndex := by
  have htop : Λ = ⊤ := by
    rw [eq_top_iff]
    intro μ _
    by_cases hC : Nonempty C
    · obtain ⟨ξ⟩ := hC
      obtain ⟨l, hl, h1⟩ := h ξ
      have hμ : μ = μ ξ • l := by
        funext x
        rw [Subsingleton.elim x ξ]
        simp [h1]
      rw [hμ]
      exact AddSubgroup.zsmul_mem _ hl _
    · have hμ : μ = 0 := funext fun x => absurd ⟨x⟩ hC
      rw [hμ]
      exact Λ.zero_mem
  rw [htop]
  exact ⟨by simp⟩

theorem two_le_ncard_components_of_not_isSimplicial (hL : LocalToricProperties k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hG : IsGoodOver X π₀ V) {η : Subalgebra k K}
    (hηV : η ∈ V) (hns : ¬ IsSimplicial V (pullback X π₀) η) : 2 ≤ (components V (pullback X π₀) η).ncard := by
  by_contra h
  have hfin := hL.fin K X π₀ V hG η hηV
  have : Finite (components V (pullback X π₀) η) := hfin.to_subtype
  have hs : (components V (pullback X π₀) η).Subsingleton :=
    (Set.ncard_le_one_iff_subsingleton).1 (by omega)
  have : Subsingleton (components V (pullback X π₀) η) := hs.coe_sort
  exact hns (finiteIndex_of_subsingleton _ (fun ξ => hL.prim K X π₀ V hG η hηV ξ))

theorem exists_int_weightedOrder_eq (hL : LocalToricProperties k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hG : IsGoodOver X π₀ V) {η : Subalgebra k K}
    (hηV : η ∈ V) (m : K) : ∃ z : ℤ, weightedOrder V (pullback X π₀) η (fun _ => 1) m = z := by
  have hfin := hL.fin K X π₀ V hG η hηV
  letI := hfin.fintype
  refine ⟨∑ ξ : components V (pullback X π₀) η, ord (pullback X π₀) ξ.1 m, ?_⟩
  rw [weightedOrder, finsum_eq_sum_of_fintype]
  push_cast
  simp

theorem isSimplicial_of_monomialLattice_eq_top (hI : IdealSheafProperties k) {V : BirationalSpace k K} {π : IdealSheaf k K} (hV : IsNormalSeparatedVariety V) (hπ : IsCoherentIdeal V π)
    {R η : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hle : R ≤ η) (htop : monomialLattice V π R = ⊤) :
    IsSimplicial V π η := by
  classical
  have hsub : components V π η ⊆ components V π R := fun x hx => ⟨hx.1, hle.trans hx.2.1, hx.2.2⟩
  let res : (components V π R → ℤ) →+ (components V π η → ℤ) :=
    { toFun := fun l x => l ⟨x.1, hsub x.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hle' : (monomialLattice V π R).map res ≤ monomialLattice V π η := by
    show (AddSubgroup.closure (tropicalization V π R '' monomials π R)).map res ≤ _
    rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact AddSubgroup.subset_closure ⟨m, monomials_subset_of_le hI hV hπ hR hη hle hm, rfl⟩
  have hT : monomialLattice V π η = ⊤ := by
    rw [eq_top_iff]
    intro μ _
    apply hle'
    refine AddSubgroup.mem_map.2 ⟨fun x => if h : x.1 ∈ components V π η then μ ⟨x.1, h⟩ else 0,
      by rw [htop]; trivial, ?_⟩
    funext x
    simp [res, x.2]
  unfold IsSimplicial
  rw [hT]
  exact ⟨by simp⟩

end ImageLattices

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices in
theorem starSubdivisionShrinksMinNonSimplicial_of_localToric (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hVr : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hL : LocalToricProperties k) (hD : StarSubdivisionCharts k) (hR : StarSubdivisionFiniteIndexIff) : StarSubdivisionShrinksMinNonSimplicial k := by
  intro K _ _ X π₀ V hG ⟨η, hη⟩
  classical
  have hηmem := hη
  obtain ⟨⟨hηV, hηst⟩, hηns, hηmin⟩ := hη
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ₀ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  have hVX : LiesOver V X := hG.2.2.2.1
  have hπV : IsCoherentIdeal V (pullback X π₀) := isCoherentIdeal_pullback hI hX hV hVX hπ₀
  obtain ⟨N₀, hN₀, hDN⟩ := hD K X π₀ V hG η hηV hηst (fun _ => 1) (fun _ => zero_lt_one)
    (fun m _ => exists_int_weightedOrder_eq hL hG hηV m) (two_le_ncard_components_of_not_isSimplicial hL hG hηV hηns)
  obtain ⟨hJ, hJm, hDt⟩ := hDN N₀ hN₀ (dvd_refl _)
  have hGW : IsGoodOver X π₀ (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) :=
    hL.isGoodOver_normalizedBlowup K X π₀ V _ hG hJ hJm
  have hW : IsNormalSeparatedVariety (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) := hGW.2.2.1
  have hoff : ∀ R ∈ V, ¬ R ≤ η → R ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀) :=
    fun R hR hRη => (hN.of_princ hV hJ hR).2 ⟨1, starIdeal_eq_spanIn_one_of_not_le hRη (apply_subset_of_isCoherentIdeal hI hV hπV hR)⟩
  have hnoold : ∀ R ∈ V, R ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀) → ¬ R ≤ η := by
    intro R hRV hRW hle
    obtain ⟨-, -, ρ, -, -, -, -, -, -, ζ, c, -, hζ, hcomps, -⟩ :=
      hDt R hRV hle R hRW (VarietyProperties.dominates_refl R)
    have hm : ζ ∈ components (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) (pullback X π₀) R := by
      rw [hcomps]
      exact Set.mem_insert _ _
    exact hζ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ImageLattices.mem_of_le_of_mem hVr hV hW hRV hRW hm.1 hm.2.1)
  have hover : LiesOver (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) V := (hN.var hV hJ).2.1.1
  have hsub : minimalNonSimplicialStrata (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) (pullback X π₀) ⊆
      minimalNonSimplicialStrata V (pullback X π₀) := by
    rintro R' ⟨⟨hR'W, hR'st⟩, hR'ns, hR'min⟩
    by_cases hR'V : R' ∈ V
    · have hR'η := hnoold R' hR'V hR'W
      have heq := components_eq_of_forall_not_le_mem (π := pullback X π₀) hVr hV hW hoff hR'V hR'W hR'η
      refine ⟨⟨hR'V, hR'st⟩, fun h => hR'ns ((isSimplicial_congr heq).2 h), fun ρ hρ hle hne => ?_⟩
      obtain ⟨hρV, hρst⟩ := hρ
      have hρη : ¬ ρ ≤ η := fun h => hR'η (hle.trans h)
      have hρW := hoff ρ hρV hρη
      exact (isSimplicial_congr (components_eq_of_forall_not_le_mem hVr hV hW hoff hρV hρW hρη)).1 (hR'min ρ ⟨hρW, hρst⟩ hle hne)
    · exfalso
      obtain ⟨R, hRV, hd⟩ := hover R' hR'W
      have hRη : R ≤ η := by
        by_contra hRη
        have hRW := hoff R hRV hRη
        have := hVr.dom_eq hW hRW hR'W (VarietyProperties.isLocalSubalgebra_of_mem hB hW hR'W) hd (VarietyProperties.dominates_refl R')
        exact hR'V (this ▸ hRV)
      obtain ⟨-, hmono, ρ, hρV, hRρ, hR'ρ, hρη, hρst, hηρ, ζ, c, hc, hζ, hcomps, hord⟩ :=
        hDt R hRV hRη R' hR'W hd
      have hρW := hoff ρ hρV hρη
      have hne : ρ ≠ R' := fun h => hR'V (h ▸ hρV)
      have hsimp := hR'min ρ ⟨hρW, hρst⟩ hR'ρ hne
      exact hR'ns (isSimplicial_of_dominates_of_components_eq_insert hB hVr hI hL hR hG hGW hoff hRV hR'W hd hρV hRρ hρη hηρ hRη hc hζ
        hcomps hord hmono hsimp)
  refine ⟨_, hJ, hJm, hGW, Set.ssubset_iff_subset_ne.2 ⟨hsub, fun h => ?_⟩, ?_⟩
  · have hmem : η ∈ minimalNonSimplicialStrata (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) (pullback X π₀) :=
      h ▸ hηmem
    exact hnoold η hηV hmem.1.1 le_rfl
  · intro R hRV hsnc
    by_cases hRη : R ≤ η
    · exfalso
      have htop := (hL.snc K X π₀ V hG R hRV).1 hsnc
      exact hηns (isSimplicial_of_monomialLattice_eq_top hI hV hπV hRV hηV hRη htop)
    · exact one_mem_starIdeal_of_not_le hRη (apply_subset_of_isCoherentIdeal hI hV hπV hRV)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end StarSubdivisionSimpliciality
