module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.AdjoinVariables

@[expose] public section

section EmbeddedCube

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
namespace EmbeddedCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
universe u
variable {k : Type u} [Field k]

noncomputable section

structure EmbeddedCube (A : LocalizedFrame k) (S : Finset Variable) where
  B : LocalizedFrame k
  e : B.K →ₐ[k] ambientField A
  j : A.K →ₐ[k] B.K
  v : ↥S → B.K
  rng : ∀ x, e x ∈ adjoinVarsField A S
  srj : ∀ y ∈ adjoinVarsField A S, ∃ x, e x = y
  ej : ∀ x, e (j x) = algebraMap A.K (ambientField A) x
  ev : ∀ a, e (v a) = ambientVar A a.1
  cube : IsCube A B j v (fun a => variableExponent a.1)

theorem exists_algebraMap_eq_of_mem_adjoinVarsField_empty (A : LocalizedFrame k) {y : ambientField A} (hy : y ∈ adjoinVarsField A ∅) : ∃ x : A.K, algebraMap A.K (ambientField A) x = y := by
  have hle : adjoinVarsField A ∅ ≤ (IsScalarTower.toAlgHom k A.K (ambientField A)).fieldRange := by
    unfold adjoinVarsField
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨x, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨x, rfl⟩
    · simp at ha
  exact hle hy

theorem exists_embeddedCube [Desingularization.LogResolution.FFiniteCharPos k] (Fm : FamilyProperties k) (h1 : IsCubeSelfOfEmpty k) (A : LocalizedFrame k) (S : Finset Variable) :
    ∃ P : EmbeddedCube A S, S = ∅ → P.B = A := by
  by_cases hS : S = ∅
  · subst hS
    have : IsEmpty ↥(∅ : Finset Variable) := ⟨fun a => Finset.notMem_empty _ a.2⟩
    refine ⟨⟨A, IsScalarTower.toAlgHom k A.K (ambientField A), AlgHom.id k A.K, fun a => isEmptyElim a,
      fun x => algebraMap_mem_adjoinVarsField A ∅ x, fun y hy => exists_algebraMap_eq_of_mem_adjoinVarsField_empty A hy, fun x => rfl, fun a => isEmptyElim a,
      h1 A _ _ _⟩, fun _ => rfl⟩
  · obtain ⟨j', F', c', pp, hc⟩ := Fm.cubeEx A (adjoinVarsField A S) (toAdjoinVarsField A S) (↥S) (adjoinVar A S) (fun a => variableExponent a.1)
      (fun a => by rcases a with ⟨(_ | ⟨_, _⟩), _⟩ <;> simp [variableExponent]) (algebraicIndependent_adjoinVar A S) (adjoin_range_union_eq_top A S)
    exact ⟨⟨⟨adjoinVarsField A S, j', F', c', pp⟩, (adjoinVarsField A S).val, toAdjoinVarsField A S, adjoinVar A S, fun x => x.2,
      fun y hy => ⟨⟨y, hy⟩, rfl⟩, fun x => rfl, fun a => rfl, hc⟩, fun h => (hS h).elim⟩

variable [Desingularization.LogResolution.FFiniteCharPos k] (Fm : FamilyProperties k) (h1 : IsCubeSelfOfEmpty k) (A : LocalizedFrame k)

def chosenEmbeddedCube (S : Finset Variable) : EmbeddedCube A S := Classical.choose (exists_embeddedCube Fm h1 A S)

theorem chosenEmbeddedCube_frame_empty : (chosenEmbeddedCube Fm h1 A ∅).B = A := Classical.choose_spec (exists_embeddedCube Fm h1 A ∅) rfl

theorem embedding_injective (S : Finset Variable) : Function.Injective (chosenEmbeddedCube Fm h1 A S).e :=
  (chosenEmbeddedCube Fm h1 A S).e.toRingHom.injective

def embeddedCubeMap {S T : Finset Variable} (h : S ⊆ T) : (chosenEmbeddedCube Fm h1 A S).B.K →ₐ[k] (chosenEmbeddedCube Fm h1 A T).B.K :=
  (AlgEquiv.ofInjectiveField (chosenEmbeddedCube Fm h1 A T).e).symm.toAlgHom.comp
    ((chosenEmbeddedCube Fm h1 A S).e.codRestrict (chosenEmbeddedCube Fm h1 A T).e.range (fun x => by
      obtain ⟨y, hy⟩ := (chosenEmbeddedCube Fm h1 A T).srj _ (adjoinVarsField_mono A h ((chosenEmbeddedCube Fm h1 A S).rng x))
      exact ⟨y, hy⟩))

theorem embedding_embeddedCubeMap {S T : Finset Variable} (h : S ⊆ T) (x : (chosenEmbeddedCube Fm h1 A S).B.K) :
    (chosenEmbeddedCube Fm h1 A T).e (embeddedCubeMap Fm h1 A h x) = (chosenEmbeddedCube Fm h1 A S).e x := by
  have := congrArg Subtype.val ((AlgEquiv.ofInjectiveField (chosenEmbeddedCube Fm h1 A T).e).apply_symm_apply
    ((chosenEmbeddedCube Fm h1 A S).e.codRestrict (chosenEmbeddedCube Fm h1 A T).e.range (fun x => by
      obtain ⟨y, hy⟩ := (chosenEmbeddedCube Fm h1 A T).srj _ (adjoinVarsField_mono A h ((chosenEmbeddedCube Fm h1 A S).rng x))
      exact ⟨y, hy⟩) x))
  exact this

end
end EmbeddedCubes
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end EmbeddedCube

section CubeSystem

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace EmbeddedCubes
noncomputable section

def sumSdiffEquiv {S T : Finset Variable} (h : S ⊆ T) : ↥S ⊕ ↥(T \ S) ≃ ↥T where
  toFun := fun x => match x with
    | Sum.inl a => ⟨a.1, h a.2⟩
    | Sum.inr a => ⟨a.1, (Finset.mem_sdiff.1 a.2).1⟩
  invFun := fun x => by
    classical
    exact if hx : x.1 ∈ S then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  left_inv := by
    classical
    rintro (a | a)
    · simp [a.2]
    · simp [(Finset.mem_sdiff.1 a.2).2]
  right_inv := by
    classical
    intro x
    by_cases hx : x.1 ∈ S <;> simp [hx]

variable (Fm : FamilyProperties k) (h1 : IsCubeSelfOfEmpty k) (h2 : CubeCancellation k) (A : LocalizedFrame k)

def cubeSystem : CubeSystem k where
  A S := (chosenEmbeddedCube Fm h1 A S).B
  i h := embeddedCubeMap Fm h1 A h
  i_refl h f := embedding_injective Fm h1 A _ (embedding_embeddedCubeMap Fm h1 A h f)
  i_i h h' f := embedding_injective Fm h1 A _ (by rw [embedding_embeddedCubeMap, embedding_embeddedCubeMap, embedding_embeddedCubeMap])
  μ v hv := (chosenEmbeddedCube Fm h1 A _).v ⟨v, hv⟩
  i_μ h v hv := embedding_injective Fm h1 A _ (by rw [embedding_embeddedCubeMap, (chosenEmbeddedCube Fm h1 A _).ev, (chosenEmbeddedCube Fm h1 A _).ev])
  cube {S T} h := by
    have hc : (embeddedCubeMap Fm h1 A h).comp (chosenEmbeddedCube Fm h1 A S).j = (chosenEmbeddedCube Fm h1 A T).j := by
      ext x
      exact embedding_injective Fm h1 A T (by rw [AlgHom.comp_apply, embedding_embeddedCubeMap, (chosenEmbeddedCube Fm h1 A S).ej, (chosenEmbeddedCube Fm h1 A T).ej])
    have H2 : IsCube A (chosenEmbeddedCube Fm h1 A T).B ((embeddedCubeMap Fm h1 A h).comp (chosenEmbeddedCube Fm h1 A S).j) (chosenEmbeddedCube Fm h1 A T).v
        (fun a => variableExponent a.1) := by rw [hc]; exact (chosenEmbeddedCube Fm h1 A T).cube
    exact h2 A (chosenEmbeddedCube Fm h1 A S).B (chosenEmbeddedCube Fm h1 A T).B (chosenEmbeddedCube Fm h1 A S).j (embeddedCubeMap Fm h1 A h) ↥S ↥(T \ S) ↥T
      (sumSdiffEquiv h) (chosenEmbeddedCube Fm h1 A S).v (chosenEmbeddedCube Fm h1 A T).v (fun a => variableExponent a.1) (chosenEmbeddedCube Fm h1 A S).cube H2
      (fun a => embedding_injective Fm h1 A T (by rw [embedding_embeddedCubeMap, (chosenEmbeddedCube Fm h1 A S).ev, (chosenEmbeddedCube Fm h1 A T).ev]; rfl))

end
end EmbeddedCubes

theorem existsCubeSystem_of_cubeCancellation (Fm : FamilyProperties k) (h1 : IsCubeSelfOfEmpty k) (h2 : CubeCancellation k) : ExistsCubeSystem k :=
  fun A => ⟨EmbeddedCubes.cubeSystem Fm h1 h2 A, EmbeddedCubes.chosenEmbeddedCube_frame_empty Fm h1 A⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end CubeSystem
