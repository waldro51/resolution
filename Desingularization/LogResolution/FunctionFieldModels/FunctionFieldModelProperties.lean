module

public import Desingularization.LogResolution.LocalPrincipalization.SncPrincipalization
public import Desingularization.LocalUniformization.ResolutionAndUniformization
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public section

section FunctionFieldModels

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped BigOperators
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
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
noncomputable def stalkImage (x : S) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun a : S.presheaf.stalk x => M.φ ((stalkToFunctionField x).hom a))
noncomputable def space : Desingularization.LogRegularModels.Model k K := Set.range M.stalkImage
end FunctionFieldModel

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def rankZeroGrading : Desingularization.LogRegularModels.TorusGrading k K 0 where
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
end Desingularization.LogResolution.SchemeModels

end FunctionFieldModels

section FunctionFieldModelProperties

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

def IsRegularAndNormalIffStalkImage : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S), (IsRegularLocalRing (S.presheaf.stalk x) ↔ IsRegularLocalRing (M.stalkImage x)) ∧
    (IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.stalkImage x))

def IsIntegrallyClosedOfIsRegular [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x : S), IsRegularLocalRing (M.stalkImage x) → IsIntegrallyClosed (M.stalkImage x)

end Desingularization.LogResolution.SchemeModels

end FunctionFieldModelProperties
