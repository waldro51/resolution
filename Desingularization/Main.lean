import Desingularization.StrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteQuasiExcellent
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.HironakaTheorem
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NonNormalCrossingsLocusFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.BlowupMulCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAtOpenImmersion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.LogResolutionOfRegular
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.LogResolutionOfRegularIntegral

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

open LogResolution.ExistenceOfResolution
open LogResolution.ExistenceOfResolution.ComponentLogResolution
open LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
open StrictNormalCrossings

private theorem resolveRegular : ExistsLogResolutionOfRegular.{u} :=
  existsLogResolutionOfRegular_of_integral
    (existsLogResolutionOfRegularIntegral isInvertibleAt_of_isIso_restrict
      (isInvertibleAtMapOfOpenImmersion stalkIsLocalizationOfGeneralization stalkIdealGeneralizationEqMap)
      isInvertibleAt_iff_isEffectiveCartier exists_eq_mul_of_le_effectiveCartier isBlowup_of_isBlowup_mul_cartier)
    isSncAt_iff_of_isIso_stalkMap

theorem logResolutionFFiniteField : LogResolutionFFiniteField.{u} := by
  intro k _ p _ _ hk X f _ _ _ _ B hsing hint
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}

  -- Resolve X by a blowup supported on its singular locus.
  obtain ⟨a, Y, π, U, hπ, ha, hreg, hprop, -, hiso, hU⟩ :=
    LogResolution.FFiniteRings.ResolutionByOneBlowup.reducedResolutionByOneBlowupOverFFiniteField
      k p hk X f
  have hb : Blowup.IsBlowupAlongIdealSheaf π a := hπ
  haveI : IsProper π := hprop
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (π ≫ f)

  -- Resolve the inverse image of B on the regular scheme Y.
  let D : TopologicalSpace.Closeds Y := ⟨π.base ⁻¹' (B : Set X), B.isClosed.preimage π.continuous⟩
  have hD : interior (D : Set Y) = ∅ := by
    have hd := FunctorialResolution.HironakaTheorem.DensePreimageBlowup.dense_preimage_of_isBlowupAlongIdealSheaf
      π a hb inferInstance _ (interior_eq_empty_iff_dense_compl.mp hint)
    rw [Set.preimage_compl] at hd
    exact interior_eq_empty_iff_dense_compl.mpr hd
  obtain ⟨b, W, ρ, hρ, hbD, hinv, hsnc⟩ :=
    resolveRegular k p hk Y (π ≫ f) hreg D D D.isClosed D.isClosed (Set.Subset.refl _) hD
      (fun y hy => simple_of_not_mem D y hy (hreg y))

  -- Realize the composite as one blowup and track its center.
  obtain ⟨J, hJ, hsupp⟩ :=
    CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup X Y W π ρ a b hb hρ
  have hproper : IsProper (ρ ≫ π) := Blowup.isProper_of_isBlowupAlongIdealSheaf hJ
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (ρ ≫ π)
  let E : TopologicalSpace.Closeds W := ⟨ρ.base ⁻¹' (D : Set Y), D.isClosed.preimage ρ.continuous⟩
  have hstrict : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E) :=
    fun w => (simple_iff_strict E w).mp (hsnc w)
  have hsub : (J.support : Set X) ⊆ B := by
    intro x hx
    rcases hsupp hx with h | ⟨y, hy, rfl⟩
    · exact hsing (ha h)
    · exact hbD hy

  -- Both centers are invertible over the original strict normal crossings locus.
  have hgood : ∀ x : X, IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x →
      IsInvertibleAt J x := by
    intro x hx
    refine isInvertibleAt_blowup_comp X Y W π ρ a J b hb hρ hJ x
      (isInvertibleAt_of_isIso_restrict X Y π a hb U hiso x ((hU x).mpr hx.1)) ?_
    rintro y rfl
    have hya : π.base y ∉ a.support := fun h => ha h hx.1
    exact hinv y ((simple_preimage_iff_off_center hb B y hya).mpr ((simple_iff_strict B _).mpr hx))
  have hopen : IsOpen {x : X | IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x} :=
    StrictNormalCrossingsLocusOpen.isOpen_setOf_isStrictNormalCrossingsDivisorAt k
      (CohenRingPBasis.GeometricallyRegularFibers.isQuasiExcellentOfFrobeniusFinite p k hk).2.2
      f (Scheme.IdealSheafData.vanishingIdeal B)
  let G : X.Opens := ⟨_, hopen⟩
  exact ⟨J, W, ρ ≫ π, hsub, hJ, hproper, fun w => (hstrict w).1, hstrict, hgood, G, rfl,
    isIso_restrict_of_isInvertibleAt X W (ρ ≫ π) J hJ G hgood⟩

end Desingularization
