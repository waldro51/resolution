module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ModelGluingConditions
public import Desingularization.LocalUniformization.ResolutionAndUniformization
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public section

section FunctionFieldModel

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

section
variable {S : Scheme.{u}} [IsIntegral S]
noncomputable def stalkToFunctionField (x : S) : S.presheaf.stalk x ⟶ S.functionField :=
  S.presheaf.stalkSpecializes ((genericPoint_spec S).specializes (Set.mem_univ x))
end

structure FunctionFieldModel (S : Scheme.{u}) [IsIntegral S] (k K : Type u) [Field k] [Field K] [Algebra k K] where
  s : S ⟶ Spec (CommRingCat.of k)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  sep : IsSeparated s
  φ : S.functionField →+* K
  bij : Function.Bijective φ
  kcomp : ∀ c : k, φ ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom (s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)))
    = algebraMap k K c

namespace FunctionFieldModel
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
noncomputable def stalkSubalgebra (x : S) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun a : S.presheaf.stalk x => M.φ ((stalkToFunctionField x).hom a))
noncomputable def space : BirationalSpace k K := Set.range M.stalkSubalgebra
def idealOfSheaf (I : S.IdealSheafData) : IdealSheaf k K := fun R =>
  {f | ∃ x, M.stalkSubalgebra x = R ∧ f ∈ spanIn R (⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U)))}
end FunctionFieldModel

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def blowup (W : BirationalSpace k K) (J : IdealSheaf k K) : BirationalSpace k K :=
  {R' | ∃ R ∈ W, ∃ j ∈ J R, j ≠ 0 ∧
    R' ∈ spec (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)) ∧ Dominates R' R}
def normalization (W : BirationalSpace k K) : BirationalSpace k K := {R' | ∃ R ∈ W, R' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization R) ∧ Dominates R' R}

def trivialGrading : TorusGrading k K 0 where
  pc := fun _ => ⊤
  one := Submodule.mem_top
  mul := fun _ _ _ _ _ _ => Submodule.mem_top
  inv := fun _ _ _ => Submodule.mem_top
  indep := by
    intro i
    have : (⨆ (j : Fin 0 → ℤ) (_ : j ≠ i), (⊤ : Submodule k K)) = ⊥ := by
      simp [Subsingleton.elim _ i]
    rw [this]; exact disjoint_bot_right
  frac := fun x => ⟨x, by simp, 1, by simp, one_ne_zero, by simp⟩

noncomputable def trivialTorusPresentation : LocalPresentation k K where
  N := 0
  τ := { toRingHom := (MvPowerSeries.C : K →+* MvPowerSeries (Fin 0) K),
          commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }
  id0 := fun f => by simp
  T := 1
  ε := Fin.elim0
  apply_radius := by simp

noncomputable def trivialChain (F : TorusVarietyWithBoundary k K 0) : PresentationChain F F.X where
  tor := trivialTorusPresentation
  isTor := ⟨rfl, fun i => Fin.elim0 i, rfl, fun l f _ => congrArg _ (Finset.prod_congr rfl fun i _ => Fin.elim0 i)⟩
  M := []
  πst := by simp
  rad := by simp
  commT := by simp
  comm := List.Pairwise.nil
  unit := by simp
  rat := by simp
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end FunctionFieldModel

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

def StalkRegularNormalIffSubalgebra : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S), (IsRegularLocalRing (S.presheaf.stalk x) ↔ IsRegularLocalRing (M.stalkSubalgebra x)) ∧
    (IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.stalkSubalgebra x))

def NormalizedBlowupEqNormalizationBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : BirationalSpace k K) (J : IdealSheaf k K),
  (∀ R ∈ W, R ∈ spec R) → (∀ R ∈ W, ∃ T ⊆ (R : Set K), J R = spanIn R T) → normalizedBlowup W J = normalization (blowup W J)

def IsVarietyOfIntegrallyClosedStalks : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K),
  (∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsNormalSeparatedVariety M.space

def IdealSheafIsCoherentIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData), I ≠ ⊥ → IsNormalSeparatedVariety M.space → IsCoherentIdeal M.space (M.idealOfSheaf I)

def GoodOfRegularOfOneMem [Desingularization.LogResolution.FFiniteCharPos k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : BirationalSpace k K) (π : IdealSheaf k K),
  IsNormalSeparatedVariety W → ∀ R ∈ W, IsRegularLocalRing R → (1 : K) ∈ π R → IsLogRegular π R

def IntegrallyClosedOfRegularModelPoint [Desingularization.LogResolution.FFiniteCharPos k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x : S), IsRegularLocalRing (M.stalkSubalgebra x) → IsIntegrallyClosed (M.stalkSubalgebra x)

def ExistsInitialFrameOfNormalModel [Desingularization.LogResolution.FFiniteCharPos k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (π : IdealSheaf k K), (∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsCoherentIdeal M.space π →
  (∀ x, IsPrincipalAt π (M.stalkSubalgebra x)) → (∀ x, (1 : K) ∈ π (M.stalkSubalgebra x) → IsRegularLocalRing (M.stalkSubalgebra x)) →
  ∃ F : TorusVarietyWithBoundary k K 0, F.X = M.space ∧ F.π = π ∧ CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
