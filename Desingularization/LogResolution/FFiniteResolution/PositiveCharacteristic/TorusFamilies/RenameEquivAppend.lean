module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section WordAppendVariables

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

noncomputable def wordAppendVarsEquiv (p : LocalPresentation k K) : (l : List (LocalPresentation k K)) → (wordExpansion (l ++ [p])).σ ≃ (wordExpansion l).σ ⊕ Fin p.N
  | [] => (Equiv.sumEmpty (Fin p.N) Empty).trans (Equiv.emptySum Empty (Fin p.N)).symm
  | q :: l => (Equiv.sumCongr (Equiv.refl (Fin q.N)) (wordAppendVarsEquiv p l)).trans (Equiv.sumAssoc _ _ _).symm

theorem coeff_wordExpansion_append_singleton (p : LocalPresentation k K) : ∀ (l : List (LocalPresentation k K)) (x : K) (d : (wordExpansion l).σ ⊕ Fin p.N →₀ ℕ),
    coeff (Finsupp.equivMapDomain (wordAppendVarsEquiv p l).symm d) ((wordExpansion (l ++ [p])).τ x) = coeff d (compExpansion (wordExpansion l).τ p.τ x)
  | [], x, d => by
    classical
    revert d
    change ∀ d : Empty ⊕ Fin p.N →₀ ℕ,
      coeff (Finsupp.equivMapDomain ((Equiv.sumEmpty (Fin p.N) Empty).trans (Equiv.emptySum Empty (Fin p.N)).symm).symm d)
        (compExpansion p.τ (fun f => (C f : MvPowerSeries Empty K)) x) =
      coeff d (compExpansion (fun f => (C f : MvPowerSeries Empty K)) p.τ x)
    intro d
    change coeff _ (p.τ (coeff _ (C x : MvPowerSeries Empty K))) = coeff _ (C (coeff _ (p.τ x)) : MvPowerSeries Empty K)
    rw [coeff_C, coeff_C, if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _)]
    have hL : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain
        ((Equiv.sumEmpty (Fin p.N) Empty).trans (Equiv.emptySum Empty (Fin p.N)).symm).symm d)).1 =
        (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
      ext a; simp [Finsupp.equivMapDomain_apply]
    rw [hL]
  | q :: l, x, d => by
    revert d
    change ∀ d : (Fin q.N ⊕ (wordExpansion l).σ) ⊕ Fin p.N →₀ ℕ,
      coeff (Finsupp.equivMapDomain ((Equiv.sumCongr (Equiv.refl (Fin q.N)) (wordAppendVarsEquiv p l)).trans
        (Equiv.sumAssoc _ _ _).symm).symm d) (compExpansion q.τ (wordExpansion (l ++ [p])).τ x) =
      coeff d (compExpansion (compExpansion q.τ (wordExpansion l).τ) p.τ x)
    intro d
    change coeff _ (q.τ (coeff _ ((wordExpansion (l ++ [p])).τ x))) =
      coeff _ (q.τ (coeff _ ((wordExpansion l).τ (coeff _ (p.τ x)))))
    set d'' : (wordExpansion l).σ ⊕ Fin p.N →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm
      ((Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).1).2,
        (Finsupp.sumFinsuppEquivProdFinsupp d).2) with hd''
    have hB : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain ((Equiv.sumCongr (Equiv.refl (Fin q.N))
        (wordAppendVarsEquiv p l)).trans (Equiv.sumAssoc _ _ _).symm).symm d)).2 = Finsupp.equivMapDomain (wordAppendVarsEquiv p l).symm d'' := by
      ext b
      rcases h : wordAppendVarsEquiv p l b with w | r <;> simp [Finsupp.equivMapDomain_apply, hd'', h]
    have hA : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain ((Equiv.sumCongr (Equiv.refl (Fin q.N))
        (wordAppendVarsEquiv p l)).trans (Equiv.sumAssoc _ _ _).symm).symm d)).1 =
        (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).1).1 := by
      ext a; simp [Finsupp.equivMapDomain_apply]
    rw [hA, hB, coeff_wordExpansion_append_singleton p l x d'']
    change coeff _ (q.τ (coeff _ ((wordExpansion l).τ (coeff _ (p.τ x))))) = _
    simp [hd'']

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits

end WordAppendVariables

section RenameEquivAppend

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_equivMapDomain_renameEquiv {σ σ' : Type} (e : σ ≃ σ') (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff (Finsupp.equivMapDomain e d) (renameEquiv K e F) = coeff d F := by
  have h : Finsupp.equivMapDomain e d = Finsupp.embDomain e.toEmbedding d := by
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain]; rfl
  rw [h]
  exact coeff_embDomain_rename e.toEmbedding F d

theorem coeff_renameEquiv {σ σ' : Type} (e : σ ≃ σ') (F : MvPowerSeries σ K) (d : σ' →₀ ℕ) :
    coeff d (renameEquiv K e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  conv_lhs => rw [show d = Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm d) by
    ext a; simp [Finsupp.equivMapDomain_apply]]
  exact coeff_equivMapDomain_renameEquiv e F _

theorem wordExpansion_append_singleton (p : LocalPresentation k K) (l : List (LocalPresentation k K)) (x : K) :
    (wordExpansion (l ++ [p])).τ x = renameEquiv K (wordAppendVarsEquiv p l).symm (compExpansion (wordExpansion l).τ p.τ x) := by
  ext d
  rw [coeff_renameEquiv, ← coeff_wordExpansion_append_singleton p l x]
  rw [show Finsupp.equivMapDomain (wordAppendVarsEquiv p l).symm (Finsupp.equivMapDomain (wordAppendVarsEquiv p l).symm.symm d) = d by
    ext a; simp [Finsupp.equivMapDomain_apply]]

section
variable {σ σ' : Type} (e : σ ≃ σ') {z : Subalgebra k K}

theorem hasCoeffsIn_renameEquiv {F : MvPowerSeries σ K} (h : HasCoeffsIn z F) : HasCoeffsIn z (renameEquiv K e F) := fun d => by
  rw [coeff_renameEquiv]; exact h _

theorem hasUnitCoeff_renameEquiv {F : MvPowerSeries σ K} (h : HasUnitCoeff z F) : HasUnitCoeff z (renameEquiv K e F) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨Finsupp.equivMapDomain e d, by rw [coeff_equivMapDomain_renameEquiv]; exact hd⟩

theorem homogenizedSum_renameEquiv {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) :
    homogenizedSum q D (fun i => renameEquiv K e (F i)) (fun i => renameEquiv K e (G i)) = renameEquiv K e (homogenizedSum q D F G) := by
  have hC : ∀ c : K, renameEquiv K e (C c : MvPowerSeries σ K) = C c := fun c => by
    rw [MvPowerSeries.c_eq_algebraMap, AlgEquiv.commutes, ← MvPowerSeries.c_eq_algebraMap]
  unfold homogenizedSum
  simp only [map_sum, map_mul, map_prod, map_pow, hC]

theorem ratiosAlgIndependent_renameEquiv {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (h : RatiosAlgIndependent z F G) :
    RatiosAlgIndependent z (fun i => renameEquiv K e (F i)) (fun i => renameEquiv K e (G i)) := by
  refine ⟨fun i => ⟨hasCoeffsIn_renameEquiv e (h.1 i).1, hasCoeffsIn_renameEquiv e (h.1 i).2.1, hasUnitCoeff_renameEquiv e (h.1 i).2.2⟩, ?_⟩
  intro D q hq hu hdeg
  rw [homogenizedSum_renameEquiv]
  exact hasUnitCoeff_renameEquiv e (h.2 D q hq hu hdeg)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits

end RenameEquivAppend
