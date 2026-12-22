module

public import Desingularization.HahnEmbedding.FiberGroupAction
public import Desingularization.HahnEmbedding.VectorSubgroupParametrization
public import Desingularization.LogResolution.HahnFieldEmbeddings.WordExtension
public import Desingularization.HahnEmbedding.ClosureMembership

@[expose] public section

section AdditiveCovers

section AlgebraicMatroid

open Set

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem algebraicMatroid_closure_eq_of_subset (L : IntermediateField k κ) {X : Set κ} (h : (L : Set κ) ⊆ X) :
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure X = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure X := by
  rw [Desingularization.AbsorbingWords.closure_intermediateField_eq_closure_union, union_eq_right.2 h]

theorem eRk_eq_eRk_add_eRk_of_subset (L : IntermediateField k κ) {X : Set κ} (h : (L : Set κ) ⊆ X) :
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk X = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk L + (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk X := by
  rw [← Desingularization.AbsorbingWords.eRk_union_intermediateField L X, union_eq_right.2 h]

theorem eRk_ne_top_of_isRkFinite {L : IntermediateField k κ} (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) :
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk L ≠ ⊤ := Matroid.eRk_ne_top_iff.2 hL

theorem isGenericTupleOver_iff_eRk {L : IntermediateField k κ} (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) {B : Set κ}
    (hB : (L : Set κ) ⊆ B) {N : ℕ} {α : Fin N → κ} :
    Desingularization.AbsorbingWords.IsGenericTupleOver L B α ↔ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk (B ∪ range α) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk B + N := by
  rw [Desingularization.AbsorbingWords.IsGenericTupleOver, eRk_eq_eRk_add_eRk_of_subset L (hB.trans subset_union_left), eRk_eq_eRk_add_eRk_of_subset L hB, add_assoc]
  exact (WithTop.add_left_inj (eRk_ne_top_of_isRkFinite hL)).symm

theorem isGenericTupleOver_iff_of_subset {L L₀ : IntermediateField k κ} (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L)
    (hL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀) {B : Set κ} (hFieldSubset : (L : Set κ) ⊆ B) (hB : (L₀ : Set κ) ⊆ B)
    {N : ℕ} {α : Fin N → κ} : Desingularization.AbsorbingWords.IsGenericTupleOver L₀ B α ↔ Desingularization.AbsorbingWords.IsGenericTupleOver L B α := by
  rw [isGenericTupleOver_iff_eRk hL hFieldSubset, isGenericTupleOver_iff_eRk hL₀ hB]

theorem subset_closure_empty (L : IntermediateField k κ) : (L : Set κ) ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure ∅ := by
  rw [Desingularization.AbsorbingWords.closure_intermediateField_eq_closure_union, union_empty]
  exact Matroid.subset_closure _ _ (subset_univ _)

theorem subset_of_isFlat {L : IntermediateField k κ} {B : Set κ} (h : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsFlat B) :
    (L : Set κ) ⊆ B :=
  (subset_closure_empty L).trans (h.closure ▸ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure_subset_closure (empty_subset B))

theorem isFlat_of_le {L L₀ : IntermediateField k κ} (hle : L ≤ L₀) {B : Set κ}
    (h : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).IsFlat B) : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsFlat B := by
  have h1 := subset_of_isFlat h
  rw [Matroid.isFlat_iff_closure_eq] at h ⊢
  rw [algebraicMatroid_closure_eq_of_subset L ((show (L : Set κ) ⊆ L₀ from hle).trans h1), ← algebraicMatroid_closure_eq_of_subset L₀ h1, h]

theorem isFiniteRankFlat_restrict_and_subset {L L₀ : IntermediateField k κ} (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L)
    (hL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀) (hle : L ≤ L₀) {B : Set κ} (h : Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ) B) :
    Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) B ∧ (L₀ : Set κ) ⊆ B :=
  ⟨⟨isFlat_of_le hle h.1, (Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff hL).2 ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff hL₀).1 h.2)⟩, subset_of_isFlat h.1⟩

theorem isAlgebraic_iff_mem_closure_empty {L : IntermediateField k κ} {x : κ} :
    IsAlgebraic L x ↔ x ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure ∅ := by
  rw [Desingularization.AbsorbingWords.AlgebraicClosureMatroid.mem_closure_iff_isAlgebraic_adjoin, Algebra.adjoin_empty, Subalgebra.isAlgebraic_bot_iff (algebraMap L κ).injective]

theorem isAlgebraic_of_le {L L₀ : IntermediateField k κ} (hle : L ≤ L₀) {x : κ}
    (h : IsAlgebraic L x) : IsAlgebraic L₀ x := by
  rw [isAlgebraic_iff_mem_closure_empty, Desingularization.AbsorbingWords.closure_intermediateField_eq_closure_union, union_empty] at h ⊢
  exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure_subset_closure hle h

end

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ] (σ : κ ≃ₐ[k] κ)
  {L L' : IntermediateField k κ} (hσ : (L' : Set κ) = σ '' L)
include hσ

theorem algebraicMatroid_closure_image (X : Set κ) : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).closure (σ '' X) = σ '' (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure X := by
  rw [Desingularization.AbsorbingWords.closure_intermediateField_eq_closure_union, Desingularization.AbsorbingWords.closure_intermediateField_eq_closure_union, hσ, ← image_union, Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closure_image_algEquiv]

theorem algebraicMatroid_eRk_image (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) (X : Set κ) :
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).eRk (σ '' X) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk X := by
  have h1 := Desingularization.AbsorbingWords.eRk_union_intermediateField L' (σ '' X)
  have h2 := Desingularization.AbsorbingWords.eRk_union_intermediateField L X
  have h3 : ∀ s, (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk (σ '' s) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk s := fun s =>
    Desingularization.AbsorbingWords.AlgebraicClosureMatroid.eRk_image_of_injective σ.toAlgHom σ.injective s
  rw [hσ, ← image_union, h3, h3, h2] at h1
  exact ((WithTop.add_left_inj (eRk_ne_top_of_isRkFinite hL)).1 h1).symm

theorem isRkFinite_image_iff (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) {X : Set κ} :
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).IsRkFinite (σ '' X) ↔ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite X := by
  rw [← Matroid.eRk_ne_top_iff, ← Matroid.eRk_ne_top_iff, algebraicMatroid_eRk_image σ hσ hL]

theorem isFlat_image_iff {X : Set κ} : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ).IsFlat (σ '' X) ↔ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsFlat X := by
  rw [Matroid.isFlat_iff_closure_eq, Matroid.isFlat_iff_closure_eq, algebraicMatroid_closure_image σ hσ,
    (image_injective.2 σ.injective).eq_iff]

theorem isFiniteRankFlat_image_iff (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) {X : Set κ} :
    Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L' κ) (σ '' X) ↔ Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) X := by
  rw [Desingularization.AbsorbingWords.IsFiniteRankFlat, Desingularization.AbsorbingWords.IsFiniteRankFlat, isFlat_image_iff σ hσ, isRkFinite_image_iff σ hσ hL]

theorem isGenericTupleOver_image_iff (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) {B : Set κ} {N : ℕ} {α : Fin N → κ} :
    Desingularization.AbsorbingWords.IsGenericTupleOver L' (σ '' B) (fun i => σ (α i)) ↔ Desingularization.AbsorbingWords.IsGenericTupleOver L B α := by
  rw [Desingularization.AbsorbingWords.IsGenericTupleOver, Desingularization.AbsorbingWords.IsGenericTupleOver, ← algebraicMatroid_eRk_image σ hσ hL B, ← algebraicMatroid_eRk_image σ hσ hL, image_union, ← range_comp]
  rfl

theorem isAlgebraic_map {x : κ} (h : IsAlgebraic L x) : IsAlgebraic L' (σ x) := by
  rw [isAlgebraic_iff_mem_closure_empty] at h ⊢
  rw [← image_empty σ, algebraicMatroid_closure_image σ hσ]
  exact mem_image_of_mem _ h

end

section
variable {κ : Type*}

theorem eRk_range_le (M : Matroid κ) {N : ℕ} (α : Fin N → κ) : M.eRk (range α) ≤ N := by
  refine (M.eRk_le_encard _).trans ?_
  rw [← image_univ]
  exact (encard_image_le _ _).trans (by simp)

theorem exists_subset_eRk_union_eq_and_subset_closure (M : Matroid κ) (hE : M.E = univ) {B : Set κ} (fB : M.IsRkFinite B)
    {N : ℕ} {α : Fin N → κ} (hα : M.eRk (B ∪ range α) = M.eRk B + N) (A : Finset κ) :
    ∃ β : Set κ, β ⊆ A ∧ M.eRk (B ∪ β ∪ range α) = M.eRk (B ∪ β) + N ∧
      (A : Set κ) ⊆ M.closure (B ∪ β ∪ range α) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simpa using hα, by simp⟩
  | insert x A hx ih =>
    obtain ⟨β, h1, h2, h3⟩ := ih
    by_cases hc : x ∈ M.closure (B ∪ β ∪ range α)
    · refine ⟨β, h1.trans (by simp), h2, ?_⟩
      rw [Finset.coe_insert, insert_subset_iff]
      exact ⟨hc, h3⟩
    · have fβ : M.IsRkFinite (B ∪ β) :=
        fB.union (M.isRkFinite_of_finite ((A.finite_toSet).subset h1))
      have e1 : B ∪ insert x β ∪ range α = insert x (B ∪ β ∪ range α) := by
        ext; simp only [mem_union, mem_insert_iff]; tauto
      have e2 : B ∪ insert x β = insert x (B ∪ β) := by
        ext; simp only [mem_union, mem_insert_iff]; tauto
      have e3 : insert x (B ∪ β) ∪ range α = insert x (B ∪ β ∪ range α) := by
        ext; simp only [mem_union, mem_insert_iff]; tauto
      have k1 : M.eRk (insert x (B ∪ β ∪ range α)) = M.eRk (B ∪ β) + N + 1 := by
        rw [M.eRk_insert_eq_add_one ⟨by simp [hE], hc⟩, h2]
      have u1 : M.eRk (insert x (B ∪ β ∪ range α)) ≤ M.eRk (insert x (B ∪ β)) + N := by
        rw [← e3]
        exact (M.eRk_union_le_eRk_add_eRk _ _).trans (add_le_add le_rfl (eRk_range_le M α))
      have u2 : M.eRk (insert x (B ∪ β)) ≤ M.eRk (B ∪ β) + 1 := M.eRk_insert_le_add_one _ _
      have ft : M.eRk (B ∪ β) ≠ ⊤ := Matroid.eRk_ne_top_iff.2 fβ
      refine ⟨insert x β, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact insert_subset_insert h1
      · rw [e1, e2]
        have u3 : M.eRk (insert x (B ∪ β)) = M.eRk (B ∪ β) + 1 := by
          refine le_antisymm u2 ?_
          have : M.eRk (B ∪ β) + 1 + N ≤ M.eRk (insert x (B ∪ β)) + N := by
            rw [add_right_comm, ← k1]; exact u1
          exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top N)).1 this
        rw [k1, u3, add_right_comm]
      · rw [Finset.coe_insert, insert_subset_iff, e1]
        refine ⟨M.mem_closure_of_mem (mem_insert _ _) (by simp [hE]), h3.trans ?_⟩
        exact M.closure_subset_closure (subset_insert _ _)

end

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem isGenericTupleOver_empty_iff (L : Type*) [Field L] [Algebra L κ] {N : ℕ} {α : Fin N → κ} :
    Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ α ↔ AlgebraicIndependent L α := by
  rw [Desingularization.AbsorbingWords.IsGenericTupleOver, empty_union, Matroid.eRk_empty, zero_add, Desingularization.AbsorbingWords.algebraicIndependent_iff_rkNat_range_eq_card,
    ← Desingularization.AbsorbingWords.cast_rkNat ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).isRkFinite_of_finite (finite_range α)), Fintype.card_fin]
  exact Nat.cast_inj

theorem isGenericTupleOver_iff_algebraicIndependent {L L₀ : IntermediateField k κ} (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L)
    (hL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀) (hle : L ≤ L₀) {N : ℕ} {α : Fin N → κ} :
    Desingularization.AbsorbingWords.IsGenericTupleOver L (L₀ : Set κ) α ↔ AlgebraicIndependent L₀ α := by
  rw [isGenericTupleOver_iff_eRk hL hle, Desingularization.AbsorbingWords.eRk_union_intermediateField L₀, ← isGenericTupleOver_empty_iff, Desingularization.AbsorbingWords.IsGenericTupleOver, empty_union,
    Matroid.eRk_empty, zero_add]
  exact WithTop.add_left_inj (eRk_ne_top_of_isRkFinite hL₀)

end

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

end AlgebraicMatroid

section AdditiveCovers

open Set Polynomial

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {κ : Type*} [Field κ]

theorem isGenericTupleOver_empty_of_finiteRank (L : Type*) [Field L] [Algebra L κ] {B : Set κ}
    (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B) {N : ℕ} {α : Fin N → κ} (h : Desingularization.AbsorbingWords.IsGenericTupleOver L B α) :
    Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ α := by
  have h1 := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_union_le_eRk_add_eRk B (range α)
  rw [h] at h1
  have h2 := eRk_range_le (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) α
  simp only [Desingularization.AbsorbingWords.IsGenericTupleOver, empty_union, Matroid.eRk_empty, zero_add]
  exact le_antisymm h2 ((ENat.add_le_add_iff_left (Matroid.eRk_ne_top_iff.2 fB)).1 h1)

theorem characterDegree_map {e : ℕ} (f : κ →+* κ) (hf : Function.Injective f) (χ : Fin e → κ[X]) :
    Desingularization.AbsorbingWords.characterDegree (fun i => (χ i).map f) = Desingularization.AbsorbingWords.characterDegree χ := by
  simp only [Desingularization.AbsorbingWords.characterDegree, natDegree_map_eq_of_injective hf]

end

section
variable {k κ G G' : Type*} [Field k] [Field κ] [Algebra k κ] [Group G] [Group G'] (p : ℕ)
  (σ : κ ≃ₐ[k] κ) {L L' : IntermediateField k κ} (hσ : (L' : Set κ) = σ '' L)
  (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) (φ : G →* G') (hφ : Function.Injective φ) {N e : ℕ}
  {h : (Fin N → κ) → κ → G} {h' : (Fin N → κ) → κ → G'} {Θ : (Fin e → κ) → G}
  {Θ' : (Fin e → κ) → G'}

include hσ hL hφ in
theorem isAdditiveCover_of_equiv (hh : ∀ α s, Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ α → h' (fun i => σ (α i)) (σ s) = φ (h α s))
    (hΘ : ∀ z, Θ' (fun i => σ (z i)) = φ (Θ z)) (hF : Desingularization.AbsorbingWords.IsAdditiveCover p L h Θ) : Desingularization.AbsorbingWords.IsAdditiveCover p L' h' Θ' := by
  have hΘ' : ∀ s, Θ' s = φ (Θ fun i => σ.symm (s i)) := fun s => by
    rw [← hΘ]; congr 1; funext i; simp
  have hgen : ∀ {B : Set κ} {α : Fin N → κ}, Desingularization.AbsorbingWords.IsGenericTupleOver L (σ.symm '' B) (fun i => σ.symm (α i)) ↔
      Desingularization.AbsorbingWords.IsGenericTupleOver L' B α := fun {B α} => by
    rw [← isGenericTupleOver_image_iff σ hσ hL]
    have e1 : σ '' (σ.symm '' B) = B := by rw [image_image]; simp
    have e2 : (fun i => σ (σ.symm (α i))) = α := by funext i; simp
    rw [e1, e2]
  have himg : ∀ B : Set κ, σ '' (σ.symm '' B) = B := fun B => by rw [image_image]; simp
  refine ⟨fun s t => ?_, ?_, fun s hs i => ?_, ?_⟩
  · rw [hΘ', hΘ', hΘ', ← map_mul, ← hF.add]
    congr 2; funext i; simp
  · have e1 : range Θ' = φ '' range Θ := by
      ext g; constructor
      · rintro ⟨s, rfl⟩; exact ⟨_, ⟨_, rfl⟩, (hΘ' s).symm⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨_, hΘ z⟩
    rw [e1, hF.onto, ← Subgroup.coe_map, Desingularization.AbsorbingWords.genericValuesSubgroup, MonoidHom.map_closure, Desingularization.AbsorbingWords.genericValuesSubgroup]
    congr 2
    ext g; constructor
    · rintro ⟨_, ⟨α, s, hα, rfl⟩, rfl⟩
      refine ⟨fun i => σ (α i), σ s, ?_, (hh α s hα).symm⟩
      have := (isGenericTupleOver_image_iff σ hσ hL (B := ∅) (α := α)).2 hα
      rwa [image_empty] at this
    · rintro ⟨α, s, hα, rfl⟩
      have h1 : Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ fun i => σ.symm (α i) := by
        have := (hgen (B := ∅)).2 hα; rwa [image_empty] at this
      refine ⟨_, ⟨_, σ.symm s, h1, rfl⟩, ?_⟩
      rw [← hh _ _ h1]; congr 1 <;> simp
  · have h1 : Θ (fun i => σ.symm (s i)) = 1 := hφ (by rw [← hΘ', hs, map_one])
    have h2 := isAlgebraic_map σ hσ (hF.ker _ h1 i)
    simpa using h2
  · intro B hB χ hχ hχB α hα B' hB' s z hs hz a b ha hb hb0 hrel
    let f : κ →+* κ := σ.symm.toAlgHom.toRingHom
    have hf : Function.Injective f := σ.symm.injective
    have fx : ∀ x, f x = σ.symm x := fun _ => rfl
    have hB₀ : Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) (σ.symm '' B) := by rw [← isFiniteRankFlat_image_iff σ hσ hL, himg]; exact hB
    have hα₀ : Desingularization.AbsorbingWords.IsGenericTupleOver L (σ.symm '' B) fun i => σ.symm (α i) := hgen.2 hα
    have hB'₀ : σ '' (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (σ.symm '' B ∪ range fun i => σ.symm (α i)) = B' := by
      rw [← algebraicMatroid_closure_image σ hσ, image_union, himg, ← range_comp, hB']
      congr 3; funext i; simp
    have mem : ∀ x, x ∈ B' ↔
        σ.symm x ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (σ.symm '' B ∪ range fun i => σ.symm (α i)) := fun x => by
      rw [← hB'₀]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨_, hx, by simp⟩
    have coef : ∀ {C : Set κ} {q : κ[X]}, Desingularization.AbsorbingWords.CoeffsMem C q → Desingularization.AbsorbingWords.CoeffsMem (σ.symm '' C) (q.map f) :=
      fun hq n => by rw [coeff_map, fx]; exact mem_image_of_mem _ (hq n)
    have coef' : ∀ {q : κ[X]}, Desingularization.AbsorbingWords.CoeffsMem B' q → Desingularization.AbsorbingWords.CoeffsMem
        ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (σ.symm '' B ∪ range fun i => σ.symm (α i))) (q.map f) :=
      fun hq n => by rw [coeff_map, fx, ← mem]; exact hq n
    have hz₀ : Θ (fun i => σ.symm (z i)) = h (fun i => σ.symm (α i)) (σ.symm s) := by
      apply hφ
      rw [← hΘ', hz, ← hh _ _ (isGenericTupleOver_empty_of_finiteRank L hB₀.2 hα₀)]
      congr 1 <;> simp
    have hχ₀ : (fun i => (χ i).map f) ≠ 0 := fun e0 => hχ (funext fun i => by
      have := congrFun e0 i
      simpa [Polynomial.map_eq_zero_iff hf] using this)
    have key := hF.characterDegree (σ.symm '' B) hB₀ (fun i => (χ i).map f) hχ₀ (fun i => coef (hχB i)) _ hα₀ _ rfl
      (σ.symm s) (fun i => σ.symm (z i)) (by rw [← mem]; exact hs) hz₀ (a.map f) (b.map f)
      (coef' ha) (coef' hb) (fun e0 => hb0 ((Polynomial.map_eq_zero_iff hf).1 e0))
      (by
        have e1 : Desingularization.AbsorbingWords.characterEval p (fun i => (χ i).map f) (fun i => σ.symm (z i)) = f (Desingularization.AbsorbingWords.characterEval p χ z) :=
          Desingularization.AbsorbingWords.characterEval_map p f χ z
        have e2 : Desingularization.AbsorbingWords.additivePolyEval p (a.map f) (σ.symm s) + Desingularization.AbsorbingWords.additivePolyEval p (b.map f) (f (Desingularization.AbsorbingWords.characterEval p χ z)) =
            σ.symm (Desingularization.AbsorbingWords.additivePolyEval p a s + Desingularization.AbsorbingWords.additivePolyEval p b (Desingularization.AbsorbingWords.characterEval p χ z)) := by
          rw [← fx s, Desingularization.AbsorbingWords.additivePolyEval_map, Desingularization.AbsorbingWords.additivePolyEval_map, ← map_add, fx]
        rw [e1, e2, ← mem]
        exact hrel)
    rw [natDegree_map_eq_of_injective hf, natDegree_map_eq_of_injective hf, characterDegree_map f hf] at key
    exact ⟨fun e0 => key.1 (by rw [e0, Polynomial.map_zero]), key.2⟩

end

section
variable {k κ G : Type*} [Field k] [Field κ] [Algebra k κ] [Group G] (p : ℕ)
  {L L₀ : IntermediateField k κ} {N e : ℕ} {h : (Fin N → κ) → κ → G} {Θ : (Fin e → κ) → G}

theorem isAdditiveCover_of_le_of_range_eq (hL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L) (hL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀) (hle : L ≤ L₀)
    (hF : Desingularization.AbsorbingWords.IsAdditiveCover p L h Θ) (honto : range Θ = (Desingularization.AbsorbingWords.genericValuesSubgroup L₀ h : Set G)) : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ h Θ := by
  refine ⟨hF.add, honto, fun s hs i => isAlgebraic_of_le hle (hF.ker s hs i), ?_⟩
  intro B hB χ hχ hχB α hα B' hB' s z hs hz a b ha hb hb0 hrel
  obtain ⟨hB1, hB2⟩ := isFiniteRankFlat_restrict_and_subset hL hL₀ hle hB
  have hFieldSubset : (L : Set κ) ⊆ B := (show (L : Set κ) ⊆ L₀ from hle).trans hB2
  have e : B' = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (B ∪ range α) := by
    rw [hB', algebraicMatroid_closure_eq_of_subset L₀ (hB2.trans subset_union_left), algebraicMatroid_closure_eq_of_subset L (hFieldSubset.trans subset_union_left)]
  exact hF.characterDegree B hB1 χ hχ hχB α ((isGenericTupleOver_iff_of_subset hL hL₀ hFieldSubset hB2).1 hα) B' e s z hs hz a b ha hb
    hb0 hrel

end

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

end AdditiveCovers

end AdditiveCovers

open Set Polynomial

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ]

theorem isGenericTupleOver_of_subset {B B₂ : Set κ} (hB : B ⊆ B₂) (fB₂ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B₂) {N : ℕ}
    {α : Fin N → κ} (h : Desingularization.AbsorbingWords.IsGenericTupleOver L B₂ α) : Desingularization.AbsorbingWords.IsGenericTupleOver L B α := by
  have h1 := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_submod (B ∪ range α) B₂
  have h2 : (B ∪ range α) ∪ B₂ = B₂ ∪ range α := by
    ext; simp only [mem_union]; have := @hB; tauto
  have h3 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B ≤ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk ((B ∪ range α) ∩ B₂) :=
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_mono (subset_inter subset_union_left hB)
  rw [h2, h, add_comm] at h1
  have h4 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B + N ≤ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (B ∪ range α) := by
    have h5 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B + N + (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B₂ ≤
        (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (B ∪ range α) + (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B₂ := by
      calc _ = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B + ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B₂ + N) := by
            rw [add_assoc, add_comm (N : ℕ∞)]
        _ ≤ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk ((B ∪ range α) ∩ B₂) + ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B₂ + N) := add_le_add h3 le_rfl
        _ ≤ _ := by rw [add_comm]; exact h1
    exact (ENat.add_le_add_iff_right (Matroid.eRk_ne_top_iff.2 fB₂)).1 h5
  refine le_antisymm ?_ h4
  exact ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_union_le_eRk_add_eRk _ _).trans (add_le_add le_rfl (eRk_range_le _ α))

end

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ]
  {G : Type*} [Group G] {N : ℕ}

def genericWordSubgroup (L : Type*) [Field L] [Algebra L κ] (B : Set κ) (h : (Fin N → κ) → κ → G) :
    Subgroup G :=
  Subgroup.closure {g | ∃ α s, Desingularization.AbsorbingWords.IsGenericTupleOver L B α ∧ g = h α s}

theorem genericWordSubgroup_anti {h : (Fin N → κ) → κ → G} {B B₂ : Set κ} (hB : B ⊆ B₂)
    (fB₂ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B₂) : genericWordSubgroup L B₂ h ≤ genericWordSubgroup L B h :=
  (Subgroup.closure_le _).2 fun _ ⟨α, s, hα, e⟩ =>
    Subgroup.subset_closure ⟨α, s, isGenericTupleOver_of_subset hB fB₂ hα, e⟩

theorem isGenericTupleOver_map_of_fixes {B : Set κ} {σ : κ ≃ₐ[L] κ} (hσ : ∀ x ∈ B, σ x = x) {α : Fin N → κ}
    (h : Desingularization.AbsorbingWords.IsGenericTupleOver L B α) : Desingularization.AbsorbingWords.IsGenericTupleOver L B fun i => σ (α i) := by
  have e1 : B ∪ range (fun i => σ (α i)) = σ '' (B ∪ range α) := by
    rw [image_union, ← range_comp]
    congr 1
    ext x; exact ⟨fun hx => ⟨x, hx, hσ x hx⟩, fun ⟨y, hy, e⟩ => by rw [← e, hσ y hy]; exact hy⟩
  have e2 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (σ '' (B ∪ range α)) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (B ∪ range α) :=
    Desingularization.AbsorbingWords.AlgebraicClosureMatroid.eRk_image_of_injective σ.toAlgHom σ.injective _
  rw [Desingularization.AbsorbingWords.IsGenericTupleOver, e1, e2]
  exact h

variable [MulDistribMulAction (κ ≃ₐ[L] κ) G]

theorem smul_mem_genericWordSubgroup {h : (Fin N → κ) → κ → G}
    (hh : ∀ (σ : κ ≃ₐ[L] κ) α s, Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ α → σ • h α s = h (fun i => σ (α i)) (σ s))
    {B : Set κ} (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B) {σ : κ ≃ₐ[L] κ} (hσ : ∀ x ∈ B, σ x = x) {g : G}
    (hg : g ∈ genericWordSubgroup L B h) : σ • g ∈ genericWordSubgroup L B h := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨α, s, hα, rfl⟩ := hx
    rw [hh σ α s (isGenericTupleOver_empty_of_finiteRank L fB hα)]
    exact Subgroup.subset_closure ⟨_, _, isGenericTupleOver_map_of_fixes hσ hα, rfl⟩
  | one => rw [smul_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [smul_mul']; exact mul_mem hx hy
  | inv x _ hx => rw [smul_inv']; exact inv_mem hx

variable [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {e : ℕ}
  {h : (Fin N → κ) → κ → G} {Θ : (Fin e → κ) → G}

theorem genericWordSubgroup_eq_range_of_isAdditiveCover (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite univ)
    (hh : ∀ (σ : κ ≃ₐ[L] κ) α s, Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ α → σ • h α s = h (fun i => σ (α i)) (σ s))
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun i => σ (s i))
    (hF : Desingularization.AbsorbingWords.IsAdditiveCover p L h Θ) {B : Set κ} (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B) :
    (genericWordSubgroup L B h : Set G) = range Θ := by
  apply subset_antisymm
  · rw [hF.onto]
    exact genericWordSubgroup_anti (empty_subset B) fB
  have h0 : Θ 0 = 1 := by
    have h1 := hF.add 0 0
    rw [add_zero] at h1
    exact mul_eq_left.1 h1.symm
  let T : Multiplicative (Fin e → κ) →* G :=
    { toFun := fun z => Θ z.toAdd, map_one' := h0, map_mul' := fun x y => hF.add _ _ }
  let K : Subgroup (Multiplicative (Fin e → κ)) := (genericWordSubgroup L B h).comap T
  have hC := Desingularization.AbsorbingWords.isConnected_identityComponent (Desingularization.AbsorbingWords.algebraicMatroidGeometry L κ hinf) Desingularization.AbsorbingWords.hasBoundedRankSupport_pi K
  have key : ∀ χ : Fin e → κ[X],
      (∀ c ∈ Desingularization.AbsorbingWords.identityComponent (κ ≃ₐ[L] κ) (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) K, Desingularization.AbsorbingWords.characterEval p χ c.toAdd = 0) → χ = 0 := by
    intro χ hχ
    by_contra hχ0
    obtain ⟨C, fC, hCχ⟩ := Desingularization.AbsorbingWords.exists_isRkFinite_coeffsMem (L := L) χ
    set B₂ := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (B ∪ C) with hB₂def
    have fB₂ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B₂ := (fB.union fC).closure
    have hB₂ : Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) B₂ := ⟨Matroid.isFlat_closure _, fB₂⟩
    have sub : B ∪ C ⊆ B₂ := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).subset_closure _ (subset_univ _)
    have hχB : ∀ i, Desingularization.AbsorbingWords.CoeffsMem B₂ (χ i) := fun i n => sub (Or.inr (hCχ i n))
    let K₂ : Subgroup (Multiplicative (Fin e → κ)) := (genericWordSubgroup L B₂ h).comap T
    have hK₂K : K₂ ≤ K := Subgroup.comap_mono (genericWordSubgroup_anti (subset_union_left.trans sub) fB₂)
    have h0' : ∀ c ∈ Desingularization.AbsorbingWords.identityComponent (κ ≃ₐ[L] κ) (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) K₂, Desingularization.AbsorbingWords.characterEval p χ c.toAdd = 0 :=
      fun c hc => hχ c (Desingularization.AbsorbingWords.identityComponent_mono hK₂K hc)
    have hK : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B₂, ∀ x ∈ K₂, σ • x ∈ K₂ := by
      intro σ hσ x hx
      change Θ (σ • x).toAdd ∈ genericWordSubgroup L B₂ h
      have e1 : (σ • x).toAdd = fun i => σ (x.toAdd i) := rfl
      rw [e1, ← hΘ]
      exact smul_mem_genericWordSubgroup hh fB₂ (fun y hy => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hσ y hy) hx
    obtain ⟨β, hβ⟩ := Desingularization.AbsorbingWords.TwistedCharacterCombination.exists_isGenericTupleOver hinf fB₂ N
    obtain ⟨t, ht⟩ := Desingularization.AbsorbingWords.exists_notMem_closure hinf (fB₂.union (Desingularization.AbsorbingWords.isRkFinite_range_of_finite (L := L) β))
    obtain ⟨z, hz⟩ : h β t ∈ range Θ := by
      rw [hF.onto]
      exact Subgroup.subset_closure ⟨β, t, isGenericTupleOver_empty_of_finiteRank L fB₂ hβ, rfl⟩
    have hzK : Multiplicative.ofAdd z ∈ K₂ := by
      change Θ z ∈ genericWordSubgroup L B₂ h
      rw [hz]
      exact Subgroup.subset_closure ⟨β, t, hβ, rfl⟩
    have hm := Desingularization.AbsorbingWords.TwistedCharacterCombination.characterEval_mem_of_isFiniteRankFlat p hB₂ hK hχB h0' hzK
    have cl0 : ∀ {x : κ}, IsAlgebraic L x → x ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (B₂ ∪ range β) :=
      fun hx => Desingularization.AbsorbingWords.TwistedCharacterCombination.mem_closure_of_isAlgebraic hx
    have key := hF.characterDegree B₂ hB₂ χ hχ0 hχB β hβ _ rfl t z ht hz 0 1
      (fun n => by rw [coeff_zero]; exact cl0 isAlgebraic_zero)
      (fun n => by
        rw [coeff_one]
        split_ifs
        · exact cl0 isAlgebraic_one
        · exact cl0 isAlgebraic_zero)
      one_ne_zero
      (by
        rw [Desingularization.AbsorbingWords.additivePolyEval_zero_left, Desingularization.AbsorbingWords.additivePolyEval_one, zero_add]
        exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).mem_closure_of_mem (Or.inl hm) (subset_univ _))
    exact key.1 rfl
  rintro _ ⟨z, rfl⟩
  have hz := Desingularization.AbsorbingWords.connectedVectorSubgroupEqZeroLocus L κ p hinf (Fin e) _ hC z fun χ hχ => by rw [key χ hχ, Desingularization.AbsorbingWords.characterEval_zero_left]
  exact Desingularization.AbsorbingWords.identityComponent_le K hz

end

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords
