module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LaurentMonomialUnits
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.SpanImageOfParameters
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResidueMapExistence
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LaurentMonomialArithmetic
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.HeightOneLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ResidueAlgHom

@[expose] public section

section ParameterCoordinates

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open IsLocalRing
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def parameterCoords {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) : Fin (C.r + C.c) → R :=
  Fin.append (fun i => ⟨C.e i, (baseUnits_mem_nonUnitsIn C hC i).1⟩) (fun l => ⟨C.y l, (freeParams_mem_nonUnitsIn C l).1⟩)

theorem coe_comp_parameterCoords {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) :
    ((↑) : R → K) ∘ parameterCoords C hC = Fin.append (fun i => (C.e i : K)) C.y := by
  funext m
  induction m using Fin.addCases with
  | left i => simp [parameterCoords, Fin.append_left]
  | right l => simp [parameterCoords, Fin.append_right]

theorem span_range_parameterCoords_eq_maximalIdeal {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) [IsLocalRing R] :
    Ideal.span (Set.range (parameterCoords C hC)) = maximalIdeal R := by
  have h1 := nonUnitsIn_eq_spanIn_baseUnits_freeParams C hC
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.nonUnitsIn_eq_image_maximalIdeal R, ← range_finAppend, ← coe_comp_parameterCoords C hC, Set.range_comp,
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.spanIn_image_coe] at h1
  exact SetLike.coe_injective ((Set.image_injective.2 Subtype.coe_injective) h1).symm

theorem ringKrullDim_eq_numMonomials_add_numFreeParams [Desingularization.LogResolution.FFiniteCharPos k] (hDP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormulaAtPoint k) {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR)
    (hR : IsPoint R) [IsLocalRing R] : ringKrullDim R = (C.r + C.c : ℕ) := by
  have hp : 1 < ringExpChar K := C.dim.1
  have hκ := Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.hasPDegree_residueField_of_isResiduePBasisLift (R := R) C.W C.res hp
  obtain ⟨-, -, -, -, hfr, -, hEssFiniteType⟩ := (subalgebraSpec_properties k).pt hR
  haveI := hEssFiniteType
  haveI := hfr
  haveI : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k R K
  haveI : Algebra.EssFiniteType k (ResidueField R) :=
    inferInstanceAs (Algebra.EssFiniteType k (R ⧸ maximalIdeal R))
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast (k := k) (K := K)
  obtain ⟨h, d', hdim, hd', hsum⟩ := hDP K R n hR hn
  obtain ⟨d1, hd1, e1⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k).hasPDegree_iff_exists_trdeg_eq.1 C.dim
  obtain ⟨d2, hd2, e2⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k).hasPDegree_iff_exists_trdeg_eq.1 hκ
  have h1 : d1 = n := by exact_mod_cast hd1.symm.trans hn
  have h2 : d2 = d' := by exact_mod_cast hd2.symm.trans hd'
  rw [hdim]
  congr 1
  omega

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

end ParameterCoordinates

section FaceIndices

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open IsLocalRing
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def faceIndices {r c : ℕ} (A : Finset (Fin r)) (B : Finset (Fin c)) : Finset (Fin (r + c)) :=
  A.map (Fin.castAddEmb c) ∪ B.map (Fin.natAddEmb r)

theorem card_faceIndices {r c : ℕ} (A : Finset (Fin r)) (B : Finset (Fin c)) :
    (faceIndices A B).card = A.card + B.card := by
  rw [faceIndices, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨l, -, hl⟩ := hy
  have := congrArg Fin.val hl
  simp at this
  omega

theorem castAdd_mem_faceIndices_iff {r c : ℕ} (A : Finset (Fin r)) (B : Finset (Fin c)) (i : Fin r) :
    Fin.castAdd c i ∈ faceIndices A B ↔ i ∈ A := by
  simp only [faceIndices, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨l, -, h⟩)
    · rwa [Fin.castAdd_inj.1 h] at hj
    · have := congrArg Fin.val h
      simp at this
      omega
  · intro h
    exact Or.inl ⟨i, h, rfl⟩

theorem natAdd_mem_faceIndices_iff {r c : ℕ} (A : Finset (Fin r)) (B : Finset (Fin c)) (l : Fin c) :
    Fin.natAdd r l ∈ faceIndices A B ↔ l ∈ B := by
  simp only [faceIndices, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨j, -, h⟩ | ⟨j, hj, h⟩)
    · have := congrArg Fin.val h
      simp at this
      omega
    · rwa [(Fin.natAdd_inj _).1 h] at hj
  · intro h
    exact Or.inr ⟨l, h, rfl⟩

theorem image_parameterCoords_faceIndices {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C)
    (A : Finset (Fin C.r)) (B : Finset (Fin C.c)) :
    ((↑) : R → K) '' (parameterCoords C hC '' (faceIndices A B : Set (Fin (C.r + C.c)))) =
      (fun i => (C.e i : K)) '' (A : Set (Fin C.r)) ∪ C.y '' (B : Set (Fin C.c)) := by
  rw [Set.image_image]
  have hz : ∀ m, ((parameterCoords C hC m : R) : K) = Fin.append (fun i => (C.e i : K)) C.y m :=
    fun m => congrFun (coe_comp_parameterCoords C hC) m
  simp only [hz]
  ext f
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_union]
  constructor
  · rintro ⟨m, hm, rfl⟩
    induction m using Fin.addCases with
    | left i =>
      exact Or.inl ⟨i, (castAdd_mem_faceIndices_iff A B i).1 hm,
        (Fin.append_left (fun i => (C.e i : K)) C.y i).symm⟩
    | right l =>
      exact Or.inr ⟨l, (natAdd_mem_faceIndices_iff A B l).1 hm,
        (Fin.append_right (fun i => (C.e i : K)) C.y l).symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact ⟨_, (castAdd_mem_faceIndices_iff A B i).2 hi, Fin.append_left (fun i => (C.e i : K)) C.y i⟩
    · exact ⟨_, (natAdd_mem_faceIndices_iff A B l).2 hl, Fin.append_right (fun i => (C.e i : K)) C.y l⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

end FaceIndices

section FaceClosureIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open IsLocalRing
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_closureIdeal_eq_spanIn_face_of_trdeg [Desingularization.LogResolution.FFiniteCharPos k] (hDP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormulaAtPoint k) {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hR : IsPoint R)
    (hC : IsSimpleNormalCrossings C) (A : Finset (Fin C.r)) (B : Finset (Fin C.c)) : ∃ ξ ∈ spec R,
      closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' A ∪ C.y '' B) ∧ (∀ i, i ∉ A → IsUnitIn ξ (C.e i)) ∧
      (∀ l, l ∉ B → IsUnitIn ξ (C.y l)) ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
        Algebra.trdeg k K = (A.card + B.card : ℕ) + Algebra.trdeg k K' := by
  have hB := subalgebraSpec_properties k
  obtain ⟨hloc, -, -, hNoeth, hfr, -, hEssFiniteType⟩ := hB.pt hR
  haveI : IsLocalRing R := hB.loc_iff.1 hloc
  haveI : IsNoetherianRing R := hNoeth
  have hKn : ∃ n : ℕ, Algebra.trdeg k K = n := by
    haveI := hEssFiniteType
    haveI := hfr
    haveI : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
    haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k R K
    exact Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast
  obtain ⟨n, hn⟩ := hKn
  have hspan := span_range_parameterCoords_eq_maximalIdeal C hC
  have hdim := ringKrullDim_eq_numMonomials_add_numFreeParams hDP C hR
  set S := faceIndices A B with hS
  set p := Ideal.span (parameterCoords C hC '' (S : Set (Fin (C.r + C.c)))) with hpdef
  haveI hp : p.IsPrime := isPrime_span_image hspan hdim S
  have hle : R ≤ localizationAt R p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hU : ∀ a : R, IsUnitIn (localizationAt R p) (a : K) ↔ a ∉ p := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hp
  refine ⟨localizationAt R p, ⟨p, hp, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [← image_parameterCoords_faceIndices C hC A B, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.spanIn_image_coe]
    ext f
    constructor
    · rintro ⟨hf, hξ⟩
      obtain ⟨-, hnu⟩ := hξ hle
      refine ⟨⟨f, hf⟩, ?_, rfl⟩
      by_contra h
      exact hnu ((hU ⟨f, hf⟩).2 h)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, fun _ => ⟨hle x.2, fun h => (hU x).1 h hx⟩⟩
  · intro i hi
    have h1 := (hU (parameterCoords C hC (Fin.castAdd C.c i))).2
      (notMem_span_image_of_notMem hspan hdim S _ (by rw [hS, castAdd_mem_faceIndices_iff]; exact hi))
    simpa [parameterCoords, Fin.append_left] using h1
  · intro l hl
    have h1 := (hU (parameterCoords C hC (Fin.natAdd C.r l))).2
      (notMem_span_image_of_notMem hspan hdim S _ (by rw [hS, natAdd_mem_faceIndices_iff]; exact hl))
    simpa [parameterCoords, Fin.append_right] using h1
  · intro K' _ _ ρ hρ
    have hξpt : IsPoint (localizationAt R p) := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeCriterion.isPoint_localizationAt hR p
    haveI : IsLocalRing (localizationAt R p) := hB.loc_iff.1 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_localizationAt hp)
    obtain ⟨h, d, hdξ, htr, hsum⟩ := hDP K (localizationAt R p) n hξpt hn
    letI : Algebra R (localizationAt R p) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    haveI : IsLocalization.AtPrime (localizationAt R p) p := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalization_atPrime_localizationAt hp hle
    have hh : ringKrullDim (localizationAt R p) = (S.card : ℕ) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (localizationAt R p), height_span_image_eq_card hspan hdim S]
      rfl
    rw [hdξ] at hh
    have hh' : h = A.card + B.card := by
      rw [← card_faceIndices A B]; exact_mod_cast hh
    have htr' : Algebra.trdeg k K' = d := by
      rw [← (Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.JacobianIffCutOut.residueFieldEquiv hB hρ).trdeg_eq, htr]
    rw [hn, htr', ← hh', ← Nat.cast_add, hsum]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

end FaceClosureIdeal

section StrictNormalCrossingsOfGoodChart

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
universe u

theorem strictNormalCrossingsProperties_of_goodChart {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hN : NormalOfSncCoordinates k) (hDP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormulaAtPoint k)
    (hGC : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartOnBasicOpen k) (hLogChartTaylorMapExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartTaylorMapExistsUnique k) (hMonomialDivEqUnitMulMonomial : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) : RegularParameterProperties k where
  normal := hN
  mem := fun C _ hC => nonUnitsIn_eq_spanIn_and_radicalIn_eq_prod C hC
  indep := fun C hE hC a b ha hb hx => coeffs_mem_nonUnitsIn_of_linearCombination_mem_sq hGC hLogChartTaylorMapExistsUnique C (isPoint_of_isEssentiallyFiniteType_of_isNormal hE (hN C hE hC)) hC a b ha hb hx
  face := fun C hE hC A B => exists_closureIdeal_eq_spanIn_face_of_trdeg hDP C (isPoint_of_isEssentiallyFiniteType_of_isNormal hE (hN C hE hC)) hC A B
  mono := fun C hE hC m hm h0 hπ => exists_isUnitIn_div_prod_pow_of_subset_radicalIn hMonomialDivEqUnitMulMonomial C (isPoint_of_isEssentiallyFiniteType_of_isNormal hE (hN C hE hC)) hC m hm h0 hπ
  coord := fun C hE hC => exists_isEtaleCoordinates_allCoords hGC hLogChartTaylorMapExistsUnique C (isPoint_of_isEssentiallyFiniteType_of_isNormal hE (hN C hE hC)) hC

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end StrictNormalCrossingsOfGoodChart
