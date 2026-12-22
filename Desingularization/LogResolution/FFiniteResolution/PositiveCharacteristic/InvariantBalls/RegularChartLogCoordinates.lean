module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TranslationBall
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LogCoordinates
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LogRegularLocalRing
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitMultiples

@[expose] public section

section PowerConductor

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Polynomial
universe u
variable {k : Type u} [Field k]

lemma le_localizationAway {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (f : K) : A ≤ localizationAway A f :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

lemma logCoord_mem_localRing {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η) (i : Fin C.r) : C.x i ∈ C.R := by
  have : C.x i ∈ nonUnitsIn C.R := by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  exact this.1

lemma freeCoord_mem_localRing {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η) (i : Fin C.c) : C.y i ∈ C.R := by
  have : C.y i ∈ nonUnitsIn C.R := by
    rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact this.1

lemma residueBasis_mem_localRing {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η) (i : Fin C.d) : C.W i ∈ C.R := by
  have := Desingularization.LogResolution.FFiniteRings.PDegree.isUnitIn_aeval_X_of_isResiduePBasisLift C.dim.1 C.res i
  simpa using this.1

lemma coord_mem_localRing {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η) (i : C.CoordinateIndex) : C.coord i ∈ C.R := by
  rcases i with i | i | i
  · exact logCoord_mem_localRing C i
  · exact freeCoord_mem_localRing C i
  · exact residueBasis_mem_localRing C i

theorem exists_isInPowerConductor_of_logCoordinates (hB : SubalgebraSpecProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K}
    (C : LogRegularLocalRing η) (L : LogCoordinates C.R (boundaryIdeal C C.R))
    (hQ : ∀ a, a ∈ L.Q ↔ ∀ i, 0 ≤ a i) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d)
    (he : ∀ i, (L.e i : K) = C.x (Fin.cast hr i)) (hy : ∀ i, L.y i = C.y (Fin.cast hc i))
    (hW : ∀ i, L.W i = C.W (Fin.cast hd i)) :
    ∃ A h, A.FG ∧ C.R ∈ spec A ∧ IsInPowerConductor C.coord A h ∧ IsUnitIn C.R h := by
  obtain ⟨affineChart, hA0, hRA0⟩ := C.pt
  let T : Set K := insert (∏ i, C.x i) (Set.range C.coord)
  have hTfin : T.Finite := (Set.finite_range _).insert _
  have hTR : T ⊆ C.R := by
    rintro z (rfl | ⟨j, rfl⟩)
    · exact Subalgebra.prod_mem _ fun i _ => logCoord_mem_localRing C i
    · exact coord_mem_localRing C j
  obtain ⟨f, hfA0, hfu, hT⟩ := hB.spread hRA0 hTfin hTR
  obtain ⟨hA1, hspec1⟩ := hB.away_chart hA0 hfA0 hfu.2.1
  have hR1 : C.R ∈ spec (localizationAway affineChart f) := by rw [hspec1]; exact ⟨hRA0, hfu⟩
  have hgen : IsGeneratedOn (localizationAway affineChart f) (boundaryIdeal C) {∏ i, C.x i} :=
    ⟨Set.singleton_subset_iff.2 (hT (Set.mem_insert _ _)), fun _ _ => rfl⟩
  obtain ⟨s, hsA1, hsu, a0, hlog⟩ :=
    hGC K (boundaryIdeal C) (localizationAway affineChart f) C.R hA1 hR1 ⟨{∏ i, C.x i}, Set.finite_singleton _, hgen⟩ L
  set A2 := localizationAway (localizationAway affineChart f) s with hA2def
  obtain ⟨hA2, hspec2⟩ := hB.away_chart hA1 hsA1 hsu.2.1
  have hR2 : C.R ∈ spec A2 := by rw [hspec2]; exact ⟨hR1, hsu⟩
  have hA2R : A2 ≤ C.R := ((hB.spec_iff.1 hR2).2).1
  have hPG := hlog.2.2.2.2.1
  have htA2 : ∀ j, C.coord j ∈ A2 := fun j => le_localizationAway _ _ (hT (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  have hcl : ∀ j, C.coord j ∈ Subring.closure ({z | ∃ g ∈ A2, z = g ^ ringExpChar K} ∪ Set.range C.coord) :=
    fun j => Subring.subset_closure (Or.inr ⟨j, rfl⟩)
  refine ⟨A2, 1, hA2.1, hR2, ⟨htA2, A2.one_mem, one_ne_zero, fun a ha => ?_⟩, ⟨C.R.one_mem, one_ne_zero, by rw [inv_one]; exact C.R.one_mem⟩⟩
  rw [one_pow, one_mul]
  refine (Subring.closure_le.2 ?_) (hPG.2.2 a ha)
  rintro z (⟨g, hg, rfl⟩ | ((⟨b, hb, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩))
  · exact Subring.subset_closure (Or.inl ⟨g, hg, rfl⟩)
  · rw [hQ] at hb
    unfold LogCharts.laurentMonomial
    rw [Units.coe_prod]
    refine Subring.prod_mem _ fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, he, ← Int.toNat_of_nonneg (hb i), zpow_natCast]
    exact Subring.pow_mem _ (hcl (Sum.inl (Fin.cast hr i))) _
  · rw [hy]; exact hcl (Sum.inr (Sum.inl (Fin.cast hc i)))
  · rw [hW]; exact hcl (Sum.inr (Sum.inr (Fin.cast hd i)))

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter

end PowerConductor

section TranslationBallConductor

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]

lemma LocalRingAtCenter.radicalIn_boundaryIdeal {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η) :
    radicalIn C.R (LocalRingAtCenter.boundaryIdeal C C.R) = radicalIn C.R {∏ i, C.x i} := by
  unfold LocalRingAtCenter.boundaryIdeal radicalIn spanIn
  rw [Submodule.span_eq]

theorem LocalRingAtCenter.exists_isTranslationBall_and_isInPowerConductor (hA : PowerSeriesMapProperties k) (hB : SubalgebraSpecProperties k) (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hS : LogCharts.LogCoordIsPBasis k) (hGC : LogCharts.LogChartOnBasicOpen k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η),
    (∃ q : PowerSeriesHom k K C.CoordinateIndex, IsTranslationBall k q C.coord C.isLogCoord ∧ C.PreservesRingAndMonomials q) ∧
    (∀ l, ∃ α : PowerSeriesHom k K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesRingAndMonomials α) ∧
    ∃ A h, A.FG ∧ C.R ∈ spec A ∧ IsInPowerConductor C.coord A h ∧ IsUnitIn C.R h := by
  intro K _ _ η C
  obtain ⟨L, hr, hc, hd, hQ, he, hy, hW⟩ :=
    RegularChartLogCoord.exists_logCoordinates_of_radicalIn_eq (k := k) C (LocalRingAtCenter.boundaryIdeal C C.R) (LocalRingAtCenter.radicalIn_boundaryIdeal k C)
  obtain ⟨q, hq, hk⟩ := LocalRingAtCenter.exists_isTranslationBall_of_logCoordinates hT hS C L hr hc hd he hy hW
  refine ⟨⟨q, hq, hk⟩, fun l => LocalRingAtCenter.exists_isCoordinateTranslation_of_isTranslationBall hA C q hq hk l, ?_⟩
  exact LocalRingAtCenter.exists_isInPowerConductor_of_logCoordinates hB hGC C L hQ hr hc hd he hy hW

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end TranslationBallConductor

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem regularChartLogCoord_of_finiteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hA : PowerSeriesMapProperties k) (hB : SubalgebraSpecProperties k) (hP : LogCharts.DimensionFormulaAtPoint k) (hMonomialDivisorEqUnitMul : LogCharts.MonomialDivisorEqUnitMulMonomial k)
    (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hS : LogCharts.LogCoordIsPBasis k) (hGC : LogCharts.LogChartOnBasicOpen k) : RegularChartLogCoord k :=
  ⟨RegularChartLogCoord.exists_logCoordinates_of_radicalIn_eq k, RegularChartLogCoord.exists_logRegularLocalRing_of_logCoordinates k, RegularChartLogCoord.logRegularLocalRing_monomial_conditions k hB hP hMonomialDivisorEqUnitMul, LocalRingAtCenter.exists_isTranslationBall_and_isInPowerConductor k hA hB hT hS hGC,
    LocalRingAtCenter.exists_logRegularLocalRing_adjoin_vars k hB⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
