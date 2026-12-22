module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogChartsOverPerfectField
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TorusCharacterMonomials
public import Desingularization.LogResolution.TorusFamilies.TorificationLatticeSplitting
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogCoordinatesGenerate
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisTaylorIntegralOfFrobeniusFinite
public import Desingularization.LogResolution.TorusFamilies.GeneratorProducts
public import Desingularization.LogResolution.TorusFamilies.LaurentMonomialUnit
public import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ResidueFieldPBasis
public import Desingularization.LogResolution.LogChartAlgebra.GradedCharts

@[expose] public section

section InvariantPartLogChart

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.Torification Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.GradedChartLocalization
universe u

theorem invariantPartIsLogChart_of_goodPointHasLogChartRing (k : Type u) [Field k] (hB : LocalizationAxioms k) (hGr : GradedChartLocalizes k) (hT : TorificationLatticeSplitting) (hGC : GoodPointHasLogChartRing k) :
    InvariantPartIsLogChart k := by
  intro K K' _ _ _ _ i μ E M c g hS R' hR' D
  obtain ⟨⟨a, r₀, f, ψ, Q'', hfg, hsat, hgen, hmem, ha2, ha1, hun⟩, -, -⟩ :=
    hT D.r D.c M D.Q D.a₀ D.wt D.q D.m₁ D.fg D.sat D.gen D.a0_mem D.unit hS.pos D.hq D.hm.1 D.hm.2.1 D.hm.2.2
  have hmem' : ∀ x : D.wt.ker, (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j := hmem
  obtain ⟨hE0, -, hspec, -⟩ := hGr K K' i μ E M c hS.tr hS.top hS.pos hS.chart hS.inv hS.unit
  have hR0 : R'.comap i ∈ Desingularization.LogRegularModels.spec (E.comap i) := hspec R' hR'
  have hL : IsLocalSubring (R'.comap i) := (hB.spec_iff.mp hR0).1
  have hER : E ≤ R' := (hB.spec_iff.mp hR').2.1
  obtain ⟨C, hC, hCR, hEC⟩ := exists_finite_le_adjoin_union_character D E hS.chart.1 hS.inv hER
  have haQ : (a : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c := (hmem' a).mpr ⟨ha1, fun j => by rw [ha2]; rfl⟩
  have hTR : i ⁻¹' C ∪ {character D a} ⊆ R'.comap i := by
    rintro r (hr | hr)
    · obtain ⟨r', hr', he⟩ := Subalgebra.mem_map.mp (hCR hr)
      rw [← inj i he]
      exact hr'
    · rw [Set.mem_singleton_iff.mp hr]
      exact character_mem_comap D ψ Q'' hmem' a haQ
  obtain ⟨s', hs'E, hs'U, hTs'⟩ := hB.spread hR0
    ((hC.preimage (inj i).injOn).union (Set.finite_singleton _)) hTR
  obtain ⟨hAch, hAspec⟩ := hB.away_chart hE0 hs'E hs'U.2.1
  have hR0A : R'.comap i ∈ Desingularization.LogRegularModels.spec (away (E.comap i) s') := by rw [hAspec]; exact ⟨hR0, hs'U⟩
  let π : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R {character D a}
  have hGen : ∃ S : Set K, S.Finite ∧ IsGeneratedOn (away (E.comap i) s') π S :=
    ⟨{character D a}, Set.finite_singleton _,
      Set.singleton_subset_iff.mpr (hTs' (Or.inr rfl)), fun R _ => rfl⟩
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ :=
    hGC K π _ _ hAch hR0A hGen (logCoordOfCharacter D ψ Q'' hmem' hB hL hfg hsat hgen a ha2 ha1 hun)
  have hA0ch := hLC.1
  have hPle := hLC.2.2.2.2.1.1
  have hLG := hLC.2.2.2.2.1.2
  have hA0spec := (hB.away_chart hAch hsA hsU.2.1).2
  have hR0A0 : R'.comap i ∈ Desingularization.LogRegularModels.spec (away (away (E.comap i) s') s) := by rw [hA0spec]; exact ⟨hR0A, hsU⟩
  have hA0R : away (away (E.comap i) s') s ≤ R'.comap i := (hB.spec_iff.mp hR0A0).2.1
  refine ⟨away (away (E.comap i) s') s, character D, map_character D, hA0ch, hR0A0, ⟨?_, ?_⟩, ?_⟩
  · rw [monoidSubalgebra_eq_monomialSubalgebra D ψ Q'' hmem']
    exact hPle
  · exact isGeneratedOverPthPowers_of_isGeneratedByPthPowersAndMonomials D ψ Q'' hmem' _ hLG
  · refine hB.mid hR' (le_trans hEC (Algebra.adjoin_le (Set.union_subset ?_ ?_))) (Algebra.adjoin_le (Set.union_subset ?_ ?_))
    · intro x hx
      obtain ⟨r, -, he⟩ := Subalgebra.mem_map.mp (hCR hx)
      have hr : r ∈ i ⁻¹' C := by rw [Set.mem_preimage, he]; exact hx
      refine Algebra.subset_adjoin (Or.inl ⟨r, ?_, he⟩)
      exact Algebra.subset_adjoin (Or.inl (hTs' (Or.inl hr)))
    · intro x hx
      exact Algebra.subset_adjoin (Or.inr hx)
    · rintro x ⟨r, hr, rfl⟩
      exact hA0R hr
    · rintro x ⟨y, hy, rfl⟩
      exact D.mem y hy

theorem invariantPartIsLogChart (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] : InvariantPartIsLogChart k :=
  invariantPartIsLogChart_of_goodPointHasLogChartRing k (localizationAxioms k) (gradedChartLocalizes_of_localizationAxioms k (localizationAxioms k)) torificationLatticeSplitting
    (goodPointHasLogChartRing_of_logCoordPBasisTaylorIntegral k p (logCoordPBasisTaylorIntegral_of_frobeniusFinite k p))

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

end InvariantPartLogChart

section WeightSpaceLogCoordinates

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

def ExistsHomogeneousLogCoord (k : Type u) [Field k] : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (G : Desingularization.LogRegularModels.TorusGrading k K j)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (A R : Subalgebra k K) (S : Set K), Desingularization.LogRegularModels.IsAffineChart A → G.IsInvariant A → R ∈ Desingularization.LogRegularModels.spec A →
  Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R {f | f ∈ A ∧ f ∈ Desingularization.LogRegularModels.nonUnits R ∧ IsHomogeneous G f} → S ⊆ A → (∀ f ∈ S, IsHomogeneous G f) → (∃ f ∈ S, f ≠ 0) →
  π R = Desingularization.LogRegularModels.spanIn R S → ∀ c : LogCoordinatesFFinite R (π R), ∃ c' : LogCoordinatesFFinite R (π R), (∀ i, IsHomogeneous G (c'.e i : K)) ∧
    ∀ i, IsHomogeneous G (c'.y i)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.WeightSpaceCharacterSpan
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.Torification.HomogeneousLogCoords Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isWeakLogChartRing_of_isLogChartRing {π : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ} (h : IsLogChartRing π A e Q y W a₀) :
    IsWeakLogChartRing π A e Q y W a₀ :=
  ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

section
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}
variable (hb : LocalizationAxioms k) (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K'))
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
include hb hp

include hR hpU in
theorem isLogRegularFFinite_localizationMaxHomogeneousSubideal (hGC : GoodPointHasLogChartRing k) (hCG : WeakLogChartRingPointsGood k) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
    (hgood : IsLogRegularFFinite (principalIdeal (i g)) R') : IsLogRegularFFinite (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p) := by
  obtain ⟨C⟩ := hgood
  obtain ⟨s, hs, hsU, a₀, hLC⟩ := hGC K' (principalIdeal (i g)) E R' hE hR
    ⟨{i g}, Set.finite_singleton _, ⟨Set.singleton_subset_iff.2 hg, fun R _ => rfl⟩⟩ C
  have hle : R' ≤ localizationMaxHomogeneousSubideal ht hinv p := le_localizationMaxHomogeneousSubideal hb ht hinv hR hp hpU
  have hmid : localizationMaxHomogeneousSubideal ht hinv p ∈ Desingularization.LogRegularModels.spec (away E s) := by
    refine hb.mid (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp) (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact le_localizationAt E _ hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hle hsU.2.2
  exact hCG K' (principalIdeal (i g)) (away E s) _ _ _ _ _ _ _ _ (isWeakLogChartRing_of_isLogChartRing hLC) _ hmid

include htop in
theorem exists_logCoord_isPowerHomogeneous (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E) (hg0 : g ≠ 0)
    (hgood : IsLogRegularFFinite (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p)) :
    ∃ C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)), (∀ j, IsPowerHomogeneous i μ (C.e j : K')) ∧
      (∀ j, IsPowerHomogeneous i μ (C.y j)) := by
  obtain ⟨C⟩ := hgood
  obtain ⟨C', h1, h2⟩ := hExistsHomogeneousLogCoord (muGrading i ht htop) (principalIdeal (i g)) E (localizationMaxHomogeneousSubideal ht hinv p) {i g} hE
    (muGrading_isInvariant i ht htop hinv) (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp) (nonUnits_localization_eq_spanIn_homogeneous hb ht hinv hp htop)
    (Set.singleton_subset_iff.2 hg)
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact (isHomogeneous_muGrading_iff i ht htop _).2 ⟨0, hasPowerWeight_zero_map i g⟩)
    ⟨i g, rfl, (map_ne_zero i).2 hg0⟩ rfl C
  exact ⟨C', fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h1 j), fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h2 j)⟩
end

section
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K')) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p))) (hLogMonomialNonunitIff : LogMonomialIsMonomialNonunitIff k)

include hp hE hg hLogMonomialNonunitIff in
theorem laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    LogCharts.laurentMonomial C.e a ∈ localizationMaxHomogeneousSubideal ht hinv p ∧ (LogCharts.laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ↔ a ≠ 0) := by
  have hsub : principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p) ⊆ localizationMaxHomogeneousSubideal ht hinv p :=
    spanIn_subset_subalgebra (Set.singleton_subset_iff.2 (le_localizationAt E _ hg))
  obtain ⟨h1, h2⟩ := hLogMonomialNonunitIff K' (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p) (isPoint_localizationMaxHomogeneousSubideal ht hinv hp hE) hsub C a ha
  exact ⟨h1.1, h2⟩

theorem parameters_mem_nonUnits (j : Fin C.c) : C.y j ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) := by
  rw [C.maxl]; exact subset_spanIn _ _ (Or.inr ⟨j, rfl⟩)

variable (hey : ∀ j, IsPowerHomogeneous i μ (C.e j : K')) (hyy : ∀ j, IsPowerHomogeneous i μ (C.y j))
include hey in
theorem isPowerHomogeneous_laurentMonomial (a : Fin C.r → ℤ) : IsPowerHomogeneous i μ (LogCharts.laurentMonomial C.e a) := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  choose we hwe using hey
  rw [laurentMonomial_eq_prod]
  exact ⟨_, hasPowerWeight_prod i hμ _ _ _ fun j _ => hasPowerWeight_zpow i hμ (hwe j) (a j)⟩

variable {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν)
include hb hG htop hR hpU hp hE hg hLogMonomialNonunitIff hey hyy hν

theorem characterMonomial_mem {x : ExponentLattice C.r C.c} (hx : x ∈ extendedMonoid C.Q C.c) : characterMonomial C.e C.y ν x ∈ R' := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  refine R'.mul_mem (R'.mul_mem ?_ ?_) (LaurentEvaluation.zpow_mem_of_isUnitIn hν _)
  · exact mem_of_mem_localization_of_isPowerHomogeneous hb ht hinv hR hp hpU htop hG (isPowerHomogeneous_laurentMonomial ht hinv C hey _) (laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero ht hinv hp hE hg C hLogMonomialNonunitIff hx.1).1
  · refine Subalgebra.prod_mem _ fun j _ => ?_
    have hyR : C.y j ∈ R' := mem_of_mem_localization_of_isPowerHomogeneous hb ht hinv hR hp hpU htop hG (hyy j) (parameters_mem_nonUnits ht hinv C j).1
    have := hx.2 j
    rw [← Int.toNat_of_nonneg this, zpow_natCast]
    exact R'.pow_mem hyR _

theorem characterMonomial_mem_nonUnits (hy0 : ∀ j, C.y j ≠ 0) {x : ExponentLattice C.r C.c} (hx : x ∈ extendedMonoid C.Q C.c) (hx0 : x.1 ≠ 0 ∨ x.2.1 ≠ 0) :
    characterMonomial C.e C.y ν x ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) := by
  have hloc : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv p) := (hb.spec_iff.1 (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp)).1
  have hle := le_localizationMaxHomogeneousSubideal hb ht hinv hR hp hpU
  rcases hx0 with h | h
  · have e : x = (x.1, 0, 0) + (0, x.2.1, x.2.2) := by ext <;> simp
    rw [e, characterMonomial_add _ _ _ hy0 hν.2.1, characterMonomial_eq_laurentMonomial, mul_comm]
    refine mul_mem_nonUnits hb hloc (hle (characterMonomial_mem hb hG ht htop hinv hR hp hpU hE hg C hLogMonomialNonunitIff hey hyy hν ?_))
      ((laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero ht hinv hp hE hg C hLogMonomialNonunitIff hx.1).2.2 h)
    exact ⟨C.Q.zero_mem, hx.2⟩
  · obtain ⟨j, hj⟩ : ∃ j, x.2.1 j ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    have hpos : 1 ≤ x.2.1 j := by have := hx.2 j; omega
    have e : x = (x - (0, Pi.single j 1, 0)) + (0, Pi.single j 1, 0) := by simp
    rw [e, characterMonomial_add _ _ _ hy0 hν.2.1, characterMonomial_single]
    refine mul_mem_nonUnits hb hloc (hle (characterMonomial_mem hb hG ht htop hinv hR hp hpU hE hg C hLogMonomialNonunitIff hey hyy hν ?_))
      (parameters_mem_nonUnits ht hinv C j)
    refine ⟨by simpa using hx.1, fun j' => ?_⟩
    by_cases hjj : j' = j
    · subst hjj; simp; omega
    · simp [Pi.single_apply, hjj]; exact hx.2 j'

end

section
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K')) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p))) (hLogMonomialNonunitIff : LogMonomialIsMonomialNonunitIff k)
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasPowerWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasPowerWeight i μ (wy j) (C.y j)) (hνw : HasPowerWeight i μ lam ν)

include hp hE hg hLogMonomialNonunitIff in
theorem exists_finset_nonUnits_subset_spanIn_characterMonomial : ∃ Gs : Finset (ExponentLattice C.r C.c), (∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c ∧ (x.1 ≠ 0 ∨ x.2.1 ≠ 0)) ∧
    Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ⊆ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) (characterMonomial C.e C.y ν '' ↑Gs) := by
  classical
  obtain ⟨T, hT⟩ := AddSubmonoid.isAddFG_iff.mp C.fg
  set Gs := (T.filter (· ≠ 0)).image (fun t => ((t, 0, 0) : ExponentLattice C.r C.c)) ∪
    Finset.univ.image (fun j => ((0, Pi.single j 1, 0) : ExponentLattice C.r C.c)) with hGs
  refine ⟨Gs, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨htT, ht0⟩ := Finset.mem_filter.1 ht'
      exact ⟨⟨hT ▸ AddSubmonoid.subset_closure htT, fun _ => le_refl _⟩, Or.inl ht0⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨⟨C.Q.zero_mem, fun j' => ?_⟩, Or.inr ?_⟩
      · by_cases h : j' = j
        · subst h; simp
        · simp [h]
      · intro h; have := congrFun h j; simp at this
  · rw [C.maxl]
    apply spanIn_subset_of_subset_spanIn
    rintro f (⟨a, haQ, ha0, rfl⟩ | ⟨j, rfl⟩)
    · have key : ∀ b (hbm : b ∈ AddSubmonoid.closure (T : Set (Fin C.r → ℤ))),
          b = 0 ∨ LogCharts.laurentMonomial C.e b ∈ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) (characterMonomial C.e C.y ν '' ↑Gs) := by
        intro b hbm
        induction hbm using AddSubmonoid.closure_induction with
        | mem t htT =>
          by_cases h : t = 0
          · exact Or.inl h
          · refine Or.inr (subset_spanIn _ _ ⟨(t, 0, 0), ?_, characterMonomial_eq_laurentMonomial _ _ _ t⟩)
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨htT, h⟩))
        | zero => exact Or.inl rfl
        | add x y hx hy ihx ihy =>
          rcases ihx with rfl | hx'
          · simpa using ihy
          · right
            rw [laurentMonomial_add, mul_comm]
            exact mul_mem_spanIn (laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero ht hinv hp hE hg C hLogMonomialNonunitIff (hT ▸ hy)).1 hx'
      rcases key a (hT ▸ haQ) with h | h
      · exact absurd h ha0
      · exact h
    · refine subset_spanIn _ _ ⟨(0, Pi.single j 1, 0), ?_, characterMonomial_single _ _ _ j⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

include hν hνw in
theorem mem_characterSpan_of_isUnitIn (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasPowerWeight i μ w a → ∃ n : ℤ, w = n * lam) {f : K'} {l : ℤ}
    (hfU : Desingularization.LogRegularModels.IsUnitIn R' f) (hf : HasPowerWeight i μ l f) : f ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨n, hn, hA, he⟩ := exists_eq_mul_zpow_of_isUnitIn hμ hν hνw hL hfU hf
  rw [he]
  have h1 : ν ^ n ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l :=
    Submodule.subset_span ⟨(0, 0, n), ⟨C.Q.zero_mem, fun _ => le_refl _⟩, by simp [linearWeight_apply, hn],
      (characterMonomial_nu _ _ _ n).symm⟩
  have := Submodule.smul_mem _ (⟨_, hA⟩ : weightZeroSubalgebra i R') h1
  rwa [Subalgebra.smul_def] at this

include hb hG htop hR hpU hp hν hwe hwy hνw in
theorem mem_span_characterMonomial_mul_weightSpace {Gs : Finset (ExponentLattice C.r C.c)}
    (hGs : Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ⊆ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) (characterMonomial C.e C.y ν '' ↑Gs))
    {f : K'} {l : ℤ} (hfR : f ∈ R') (hfU : ¬ Desingularization.LogRegularModels.IsUnitIn R' f) (hf : HasPowerWeight i μ l f) :
    f ∈ Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b} := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have h1 := mem_nonUnits_localization_of_isPowerHomogeneous hb ht hinv hR hp hpU htop hG ⟨l, hf⟩ hfR hfU
  have h2 := hGs h1
  have hS : ∀ s ∈ characterMonomial C.e C.y ν '' ↑Gs, IsPowerHomogeneous i μ s := by
    rintro _ ⟨x, -, rfl⟩; exact ⟨_, hasPowerWeight_characterMonomial _ _ _ hμ hwe hwy hνw x⟩
  have h3 := mem_spanIn_of_mem_spanIn_localization hb ht hinv hR hp hpU htop hG hS ⟨l, hf⟩ h2
  have h4 := mem_span_weightZeroSubalgebra_of_mem_spanIn hb hG ht htop hinv hR hS hf h3
  refine Submodule.span_le.2 ?_ h4
  rintro z ⟨s, ⟨x, hx, rfl⟩, a, ha, hah, hz, rfl⟩
  by_cases h0 : a * characterMonomial C.e C.y ν x = 0
  · rw [h0]; exact Submodule.zero_mem _
  · have hw := hasPowerWeight_of_mul i ht (by rwa [mul_comm]) (hasPowerWeight_characterMonomial _ _ _ hμ hwe hwy hνw x) (by rwa [mul_comm]) hah
    exact Submodule.subset_span ⟨x, hx, a, ⟨ha, hw⟩, mul_comm _ _⟩

include hν hy0 hνw in
theorem characterMonomial_mul_mem_characterSpan {y : ExponentLattice C.r C.c} (hy : y ∈ extendedMonoid C.Q C.c) {l : ℤ} {b : K'}
    (hb' : b ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l) :
    characterMonomial C.e C.y ν y * b ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) (l + linearWeight we wy lam y) := by
  induction hb' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, hxl, rfl⟩ := hz
    refine Submodule.subset_span ⟨y + x, add_mem_extendedMonoid hy hx, by rw [map_add, hxl, add_comm], ?_⟩
    rw [characterMonomial_add _ _ _ hy0 hν.2.1]
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have e : characterMonomial C.e C.y ν y * (a • b) = a • (characterMonomial C.e C.y ν y * b) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ a hb

end

section
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) (ht : Transcendental i.fieldRange μ)
  {R' : Subalgebra k K'} (hloc : IsLocalSubring R') (hle : E ≤ R') {M : ℕ} (hM : 0 < M) {c : K}
  (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {hinv : IsPowerInvariant i μ E} {p : Ideal E} {g : K}
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)))
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasPowerWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasPowerWeight i μ (wy j) (C.y j)) (hνw : HasPowerWeight i μ lam ν)
  (Gs : Finset (ExponentLattice C.r C.c))
  (hGensNonunitMonomial : ∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c ∧ characterMonomial C.e C.y ν x ∈ R' ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R' (characterMonomial C.e C.y ν x))

include hν hy0 hνw in
theorem generatorPowerSpan_le_characterSpan_sup_succ (hstep : ∀ l f, f ∈ weightSpace i μ R' l → f ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b})
    (hGQ : ∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c) (n : ℕ) (l : ℤ) :
    generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs n l ≤
      characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔ generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs (n + 1) l := by
  classical
  rw [generatorPowerSpan, Submodule.span_le]
  rintro z ⟨α, hα, b, hbV, rfl⟩
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 (hstep _ b hbV)
  rw [mul_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · rw [generatorProd_eq_characterMonomial_sum _ _ _ _ hy0 hν.2.1]
    have hQ : ∑ x : Gs, α x • (x : ExponentLattice C.r C.c) ∈ extendedMonoid C.Q C.c :=
      sum_mem_extendedMonoid _ _ fun x _ => nsmul_mem_extendedMonoid (hGQ x x.2) _
    have := characterMonomial_mul_mem_characterSpan ht hinv C hν hy0 hνw hQ hb1
    convert this using 2
    rw [← generatorProdWeight_eq_weight_sum]; ring
  · clear hbV
    induction hb2 using Submodule.span_induction with
    | mem z' hz' =>
      obtain ⟨x, hx, b', hb', rfl⟩ := hz'
      apply Submodule.subset_span
      refine ⟨α + Pi.single ⟨x, hx⟩ 1, ?_, b', ?_, ?_⟩
      · simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, Finset.sum_pi_single', if_pos (Finset.mem_univ _)]; omega
      · convert hb' using 2; rw [generatorProdWeight_add, generatorProdWeight_single]; push_cast; ring
      · rw [generatorProd_add, generatorProd_single]; ring
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b' _ _ ha hb'' => rw [mul_add]; exact Submodule.add_mem _ ha hb''
    | smul a b' _ hb'' =>
      have e : generatorProd C.e C.y ν Gs α * (a • b') = a • (generatorProd C.e C.y ν Gs α * b') := by
        simp only [Subalgebra.smul_def, smul_eq_mul]; ring
      rw [e]; exact Submodule.smul_mem _ a hb''

end

section
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) (ht : Transcendental i.fieldRange μ)
  {R' : Subalgebra k K'} (hloc : IsLocalSubring R') (hle : E ≤ R') {M : ℕ} (hM : 0 < M) {c : K}
  (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {hinv : IsPowerInvariant i μ E} {p : Ideal E} {g : K}
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)))
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasPowerWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasPowerWeight i μ (wy j) (C.y j)) (hνw : HasPowerWeight i μ lam ν)
  (Gs : Finset (ExponentLattice C.r C.c))
  (hGensNonunitMonomial : ∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c ∧ characterMonomial C.e C.y ν x ∈ R' ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R' (characterMonomial C.e C.y ν x))
  (hstep : ∀ l f, f ∈ weightSpace i μ R' l → f ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b})

include hν hy0 hνw hGensNonunitMonomial hstep in
theorem weightSpace_le_characterSpan_sup_generatorPowerSpan (n : ℕ) (l : ℤ) : weightSpace i μ R' l ≤ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
    generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs n l := by
  induction n with
  | zero =>
    intro f hf
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    exact ⟨0, Nat.zero_le _, f, by simpa [generatorProdWeight_zero] using hf, by rw [generatorProd_zero, one_mul]⟩
  | succ n ih =>
    exact ih.trans (sup_le le_sup_left (generatorPowerSpan_le_characterSpan_sup_succ ht C hν hy0 hνw Gs hstep (fun x hx => (hGensNonunitMonomial x hx).1) n l))

include hb hloc hle hM hu ht hν hy0 hwe hwy hνw hGensNonunitMonomial in
theorem generatorPowerSpan_le_nonunitsIdeal_smul_weightSpace (l : ℤ) : generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs (Gs.card * M + 1) l ≤
    nonunitsIdeal (i := i) hb hloc • weightSpace i μ R' l := by
  classical
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  rw [generatorPowerSpan, Submodule.span_le]
  rintro z ⟨α, hα, b, hbV, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, M ≤ α x := by
    by_contra h
    push Not at h
    have h1 : ∑ x, α x ≤ ∑ _x : Gs, M := Finset.sum_le_sum fun x _ => (h x).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h1
    omega
  set β : Gs → ℕ := α - Pi.single x M with hβ
  have hαβ : α = β + Pi.single x M := by
    funext x'
    by_cases h : x' = x
    · subst h; simp [hβ]; omega
    · simp [hβ, h]
  have hgpR : ∀ γ : Gs → ℕ, generatorProd C.e C.y ν Gs γ ∈ R' := fun γ =>
    Subalgebra.prod_mem _ fun x _ => R'.pow_mem (hGensNonunitMonomial x x.2).2.1 _
  have hgpw : ∀ γ : Gs → ℕ, HasPowerWeight i μ (generatorProdWeight Gs (linearWeight we wy lam) γ) (generatorProd C.e C.y ν Gs γ) := fun γ =>
    hasPowerWeight_prod i hμ _ _ _ fun x _ => hasPowerWeight_pow i hμ (hasPowerWeight_characterMonomial _ _ _ hμ hwe hwy hνw x) (γ x)
  have hb2 : generatorProd C.e C.y ν Gs β * b ∈ weightSpace i μ R' (l - M * linearWeight we wy lam x) := by
    refine ⟨R'.mul_mem (hgpR β) hbV.1, ?_⟩
    have := hasPowerWeight_mul i hμ (hgpw β) hbV.2
    convert this using 1
    rw [hαβ, generatorProdWeight_add, generatorProdWeight_single]; ring
  have := pow_mul_mem_nonunitsIdeal_smul_weightSpace hb hloc hle ht hM hu (hGensNonunitMonomial x x.2).2.1 (hGensNonunitMonomial x x.2).2.2 (hasPowerWeight_characterMonomial _ _ _ hμ hwe hwy hνw x) hb2
  rw [show l - M * linearWeight we wy lam x + M * linearWeight we wy lam x = l by ring] at this
  have e : generatorProd C.e C.y ν Gs α * b = characterMonomial C.e C.y ν x ^ M * (generatorProd C.e C.y ν Gs β * b) := by
    rw [hαβ, generatorProd_add, generatorProd_single]; ring
  rw [SetLike.mem_coe, e]; exact this

include hb hloc hle hM hu ht hν hy0 hwe hwy hνw hGensNonunitMonomial hstep in
theorem weightSpace_le_characterSpan (hfg : ∀ l, (weightSpace i μ R' l).FG) (l : ℤ) :
    weightSpace i μ R' l ≤ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l := by
  have h1 := weightSpace_le_characterSpan_sup_generatorPowerSpan ht C hν hy0 hνw Gs hGensNonunitMonomial hstep (Gs.card * M + 1) l
  have h2 : weightSpace i μ R' l ≤ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
      nonunitsIdeal (i := i) hb hloc • weightSpace i μ R' l :=
    h1.trans (sup_le_sup_left (generatorPowerSpan_le_nonunitsIdeal_smul_weightSpace hb ht hloc hle hM hu C hν hy0 hwe hwy hνw Gs hGensNonunitMonomial l) _)
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (hfg l) (nonunitsIdeal_le_jacobson_bot (i := i) hb hloc) h2

include hν hy0 hνw hGensNonunitMonomial in
theorem map_mem_spanIn_characterMonomial_of_mem_nonUnits
    (hNU : ∀ l f, f ∈ R' → ¬ Desingularization.LogRegularModels.IsUnitIn R' f → HasPowerWeight i μ l f → f ∈ Submodule.span (weightZeroSubalgebra i R')
      {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b})
    (hspan : ∀ l, weightSpace i μ R' l ≤ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l)
    (hQR : ∀ x ∈ extendedMonoid C.Q C.c, characterMonomial C.e C.y ν x ∈ R') {f : K} (hf : f ∈ Desingularization.LogRegularModels.nonUnits (R'.comap i)) :
    i f ∈ Desingularization.LogRegularModels.spanIn (weightZeroSubalgebra i R') {h | ∃ x ∈ extendedMonoid C.Q C.c, linearWeight we wy lam x = 0 ∧ x ≠ 0 ∧ h = characterMonomial C.e C.y ν x} := by
  have hfR : i f ∈ R' := hf.1
  have hfU : ¬ Desingularization.LogRegularModels.IsUnitIn R' (i f) := fun h => hf.2 (LaurentEvaluation.isUnitIn_comap i h)
  have h1 := hNU 0 (i f) hfR hfU (hasPowerWeight_zero_map i f)
  show i f ∈ Submodule.span (weightZeroSubalgebra i R') _
  refine Submodule.span_le.2 ?_ h1
  rintro z ⟨x, hx, b, hbV, rfl⟩
  have hbN := hspan _ hbV
  clear hbV
  induction hbN using Submodule.span_induction with
  | mem z' hz' =>
    obtain ⟨x', hx', hwx', rfl⟩ := hz'
    apply Submodule.subset_span
    refine ⟨x + x', add_mem_extendedMonoid (hGensNonunitMonomial x hx).1 hx', by rw [map_add, hwx']; ring, fun h0 => ?_,
      (characterMonomial_add _ _ _ hy0 hν.2.1 _ _).symm⟩
    apply (hGensNonunitMonomial x hx).2.2
    have e1 : characterMonomial C.e C.y ν x * characterMonomial C.e C.y ν x' = 1 := by
      rw [← characterMonomial_add _ _ _ hy0 hν.2.1, h0, characterMonomial_zero]
    have hx0 : characterMonomial C.e C.y ν x ≠ 0 := fun h => by rw [h, zero_mul] at e1; exact zero_ne_one e1
    refine ⟨(hGensNonunitMonomial x hx).2.1, hx0, ?_⟩
    rw [show (characterMonomial C.e C.y ν x)⁻¹ = characterMonomial C.e C.y ν x' from (eq_inv_of_mul_eq_one_right e1).symm]
    exact hQR x' hx'
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b' _ _ ha hb'' => rw [mul_add]; exact Submodule.add_mem _ ha hb''
  | smul a b' _ hb'' =>
    have e : characterMonomial C.e C.y ν x * (a • b') = a • (characterMonomial C.e C.y ν x * b') := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ a hb''

end

section
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'} (hb : LocalizationAxioms k) (hG : GradingProperties k)
  (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K')) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)))

include hb hG htop hR hp hpU hE hg in
theorem radical_eq_radical_laurentMonomial (hLogMonomialNonunitIff : LogMonomialIsMonomialNonunitIff k) (hey : ∀ j, IsPowerHomogeneous i μ (C.e j : K')) {a₀ : Fin C.r → ℤ} (ha₀ : a₀ ∈ C.Q)
    (hrad : Desingularization.LogRegularModels.radical (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)) = Desingularization.LogRegularModels.radical (localizationMaxHomogeneousSubideal ht hinv p) {LogCharts.laurentMonomial C.e a₀}) :
    Desingularization.LogRegularModels.radical R' {i g} = Desingularization.LogRegularModels.radical R' {LogCharts.laurentMonomial C.e a₀} := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hgRs : i g ∈ localizationMaxHomogeneousSubideal ht hinv p := le_localizationAt E _ hg
  have hmRs := (laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero ht hinv hp hE hg C hLogMonomialNonunitIff ha₀).1
  have hmh := isPowerHomogeneous_laurentMonomial ht hinv C hey a₀
  have hgh : IsPowerHomogeneous i μ (i g) := ⟨0, hasPowerWeight_zero_map i g⟩
  apply Set.Subset.antisymm
  · have h1 : i g ∈ Desingularization.LogRegularModels.radical (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)) :=
      ⟨hgRs, 1, by rw [pow_one]; exact subset_spanIn _ _ (subset_spanIn _ _ rfl)⟩
    rw [hrad] at h1
    obtain ⟨-, N, hN⟩ := h1
    have := mem_spanIn_of_mem_spanIn_localization hb ht hinv hR hp hpU htop hG (S := {LogCharts.laurentMonomial C.e a₀})
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hmh)
      (by obtain ⟨l, hl⟩ := hgh; exact ⟨N * l, hasPowerWeight_pow i hμ hl N⟩) hN
    exact radical_singleton_subset_of_pow_mem R' N this
  · have h1 : LogCharts.laurentMonomial C.e a₀ ∈ Desingularization.LogRegularModels.radical (localizationMaxHomogeneousSubideal ht hinv p) {LogCharts.laurentMonomial C.e a₀} :=
      ⟨hmRs, 1, by rw [pow_one]; exact subset_spanIn _ _ rfl⟩
    rw [← hrad] at h1
    obtain ⟨-, N, hN⟩ := h1
    have hN' : LogCharts.laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) {i g} :=
      spanIn_subset_of_subset_spanIn (fun x hx => hx) hN
    have := mem_spanIn_of_mem_spanIn_localization hb ht hinv hR hp hpU htop hG (S := {i g})
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hgh)
      (by obtain ⟨l, hl⟩ := hmh; exact ⟨N * l, hasPowerWeight_pow i hμ hl N⟩) hN'
    exact radical_singleton_subset_of_pow_mem R' N this

include hb hG htop hR hp hpU hE hg in
theorem exists_mem_extendedMonoid_linearWeight_eq_one (hMonomialIsUnitMulLogMonomial : MonomialIsUnitMulLogMonomial k) (hμE : μ ∈ E) (hgμ : i g ∈ Desingularization.LogRegularModels.radical E {μ}) {lam : ℤ}
    (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasPowerWeight i μ w a → ∃ n : ℤ, w = n * lam) {we : Fin C.r → ℤ}
    (hwe : ∀ j, HasPowerWeight i μ (we j) (C.e j : K')) (wy : Fin C.c → ℤ) :
    ∃ m₁ : ExponentLattice C.r C.c, m₁ ∈ extendedMonoid C.Q C.c ∧ m₁.2.1 = 0 ∧ linearWeight we wy lam m₁ = 1 := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hμRs : μ ∈ localizationMaxHomogeneousSubideal ht hinv p := le_localizationAt E _ hμE
  have hMono : μ ∈ Desingularization.LogRegularModels.monomials (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p) := by
    refine ⟨hμRs, hμ, ?_⟩
    intro f hf
    obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton _ _ _).1 hf
    obtain ⟨-, n, hn⟩ := hgμ
    obtain ⟨s, hs, hsμ⟩ := (mem_spanIn_singleton _ _ _).1 hn
    refine ⟨(localizationMaxHomogeneousSubideal ht hinv p).mul_mem hr (le_localizationAt E _ hg), n, (mem_spanIn_singleton _ _ _).2
      ⟨r ^ n * s, (localizationMaxHomogeneousSubideal ht hinv p).mul_mem ((localizationMaxHomogeneousSubideal ht hinv p).pow_mem hr n) (le_localizationAt E _ hs), ?_⟩⟩
    rw [mul_pow, hsμ]; ring
  obtain ⟨a, haQ, hU⟩ := hMonomialIsUnitMulLogMonomial K' (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p) (isPoint_localizationMaxHomogeneousSubideal ht hinv hp hE) C μ hMono
  have hwm : HasPowerWeight i μ (∑ j, a j * we j) (LogCharts.laurentMonomial C.e a) := by
    rw [laurentMonomial_eq_prod]; exact hasPowerWeight_prod i hμ _ _ _ fun j _ => hasPowerWeight_zpow i hμ (hwe j) (a j)
  have hw : HasPowerWeight i μ (1 + -(∑ j, a j * we j)) (μ / LogCharts.laurentMonomial C.e a) := by
    rw [div_eq_mul_inv]; exact hasPowerWeight_mul i hμ ⟨1, by simp⟩ (hasPowerWeight_inv i hwm)
  have hU' := isUnitIn_of_isUnitIn_localization hb ht hinv hR hp hpU htop hG ⟨_, hw⟩ hU
  obtain ⟨n, hn⟩ := hL _ _ hU' hw
  refine ⟨(a, 0, n), ⟨haQ, fun _ => le_refl _⟩, rfl, ?_⟩
  simp only [linearWeight_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  linarith

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.WeightSpaceCharacterSpan

end WeightSpaceLogCoordinates

section HomogeneousLogCoordinatesExist

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.Torification.HomogeneousLogCoords Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing IsLocalRing
universe u

private theorem ne_zero_of_isPBasis (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → R) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (j : ι) : t j ≠ 0 := by
  intro h0
  obtain ⟨a, -, hu⟩ := h 0
  let I₁ : ι → Fin p := fun l => if l = j then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩
  let a1 : (ι → Fin p) → R := fun I => if I = I₁ then 1 else 0
  have hI : (∏ l, t l ^ ((I₁ l : Fin p) : ℕ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [I₁, h0])
  have h1 := hu a1 (by
    show (0 : R) = ∑ I, (∏ l, t l ^ ((I l : Fin p) : ℕ)) * a1 I ^ p
    rw [Finset.sum_eq_single I₁]
    · rw [hI, zero_mul]
    · intro I _ hI'; simp [a1, hI', zero_pow hp.out.ne_zero]
    · simp)
  have h2 := hu (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
  have h3 := congrFun (h1.trans h2.symm) I₁
  simp [a1] at h3

theorem homogeneousLogCoordinatesExist_of_existsHomogeneousLogCoord (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [hpp : Fact p.Prime] [CharP k p]
    (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) : HomogeneousLogCoordinatesExist k := by
  haveI : Desingularization.LogResolution.FFiniteCharPos k := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite k p
  have hb : LocalizationAxioms k := localizationAxioms k
  have hG : GradingProperties k := gradingProperties k hb
  have hGL : GradedLocalChart k := TorificChartData.GradedChartLocalization.gradedChartLocalizes_of_localizationAxioms k hb
  have hGC : GoodPointHasLogChartRing k := goodPointHasLogChartRing_of_logCoordPBasisTaylorIntegral k p (logCoordPBasisTaylorIntegral_of_frobeniusFinite k p)
  have hCG : WeakLogChartRingPointsGood k := weakLogChartRingPointsGood k p
  have hMonomialIsUnitMulLogMonomial : MonomialIsUnitMulLogMonomial k := GoodPointProperties.monomialIsUnitMulLogMonomial k
  have hLogMonomialNonunitIff : LogMonomialIsMonomialNonunitIff k := logMonomialIsMonomialNonunitIff k
  intro K K' _ _ _ _ i μ E M c g hTS R' hR hgood
  obtain ⟨ht, htop, hM, hE, hinv, hu, hgE, hg0, hμE, hgμ⟩ := hTS
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP K' p := charP_of_injective_algebraMap (algebraMap k K').injective p
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  have hlocR' : IsLocalSubring R' := (hb.spec_iff.1 hR).1
  obtain ⟨P0, hP0, hpU, -, -⟩ := hb.atPrime hle hR
  have hgRs := TorificChartData.WeightSpaceCharacterSpan.isLogRegularFFinite_localizationMaxHomogeneousSubideal hb ht hinv hR hP0 hpU hGC hCG hE hgE hgood
  obtain ⟨C, hey, hyy⟩ := TorificChartData.WeightSpaceCharacterSpan.exists_logCoord_isPowerHomogeneous hb ht hinv hP0 htop hExistsHomogeneousLogCoord hE hgE hg0 hgRs
  choose we hwe using hey
  choose wy hwy using hyy
  have hey' : ∀ j, IsPowerHomogeneous i μ (C.e j : K') := fun j => ⟨we j, hwe j⟩
  have hyy' : ∀ j, IsPowerHomogeneous i μ (C.y j) := fun j => ⟨wy j, hwy j⟩
  obtain ⟨lam, ν, hν, hνw, hL⟩ := exists_isUnitIn_hasPowerWeight_generator (i := i) hμ R'
  have huR : Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * i c) := LaurentEvaluation.isUnitIn_mono hle hu
  have huw : HasPowerWeight i μ M (μ ^ M * i c) := ⟨c, by rw [zpow_natCast]; ring⟩
  obtain ⟨q, hq⟩ := hL _ _ huR huw
  have hlam0 : lam ≠ 0 := by rintro rfl; simp at hq; omega
  obtain ⟨hchart0, -, hcl3, -⟩ := hGL K K' i μ E M c ht htop hM hE hinv hu
  have hPt0 : IsPoint (R'.comap i) := ⟨E.comap i, hchart0, hcl3 R' hR⟩
  haveI : IsLocalRing (R'.comap i) := hb.loc_iff.1 (hb.spec_iff.1 (hcl3 R' hR)).1
  haveI : CharP (R'.comap i) p := charP_of_injective_algebraMap (algebraMap k (R'.comap i)).injective p
  haveI : CharP (ResidueField (R'.comap i)) p :=
    charP_of_injective_algebraMap (algebraMap k (ResidueField (R'.comap i))).injective p
  have hFR := RegularPointGood.isFrobeniusFinite_of_isPoint p (R'.comap i) hPt0
  have hFk := RegularPointGood.isFrobeniusFinite_residueField p (R'.comap i) hFR
  obtain ⟨⟨d, Wb, hWb⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p (ResidueField (R'.comap i)) hFk
  choose Wl hWl using fun j => residue_surjective (Wb j)
  have hWres : IsResidueFieldPBasis p (R'.comap i) (fun j => (Wl j : K)) := by
    refine RegularPointGood.isResidueFieldPBasis_of_isPBasis_residue p (R'.comap i) Wl ?_
    have : (fun j => residue (R'.comap i) (Wl j)) = Wb := funext hWl
    rw [this]; exact hWb
  set W : Fin d → K := fun j => (Wl j : K) with hWdef
  have hSpec : localizationMaxHomogeneousSubideal ht hinv P0 ∈ Desingularization.LogRegularModels.spec E := localizationMaxHomogeneousSubideal_mem_spec ht hinv hP0
  have hlocS : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv P0) := (hb.spec_iff.1 hSpec).1
  have hleS : R' ≤ localizationMaxHomogeneousSubideal ht hinv P0 := le_localizationMaxHomogeneousSubideal hb ht hinv hR hP0 hpU
  have hPtS : IsPoint (localizationMaxHomogeneousSubideal ht hinv P0) := isPoint_localizationMaxHomogeneousSubideal ht hinv hP0 hE
  have hmap : (R'.comap i).map i ≤ localizationMaxHomogeneousSubideal ht hinv P0 := fun x hx => hleS (weightZeroSubalgebra_le R' hx)
  have hνS : Desingularization.LogRegularModels.IsUnitIn (localizationMaxHomogeneousSubideal ht hinv P0) ν := LaurentEvaluation.isUnitIn_mono hleS hν
  have hRS := TorificChartData.ResidueFieldPBasis.isResidueFieldPBasis_cons p hb i (R'.comap i) (localizationMaxHomogeneousSubideal ht hinv P0) ν W hlocS hmap hνS
    (fun s a ha => isUnitIn_sum_mul_pow_iff hb hG ht htop hinv hR hP0 hpU hlam0 hν hνw s a ha)
    (exists_adjoin_mul_sub_mem_nonUnits hb hG ht htop hinv hR hP0 hpU hν hνw hL) hWres
  have hCres : IsResidueFieldPBasis p (localizationMaxHomogeneousSubideal ht hinv P0) C.W := by
    have := C.res; rwa [ringExpChar.eq K' p] at this
  have hCd : C.d = d + 1 := TorificChartData.ResidueFieldPBasis.card_eq_of_isResidueFieldPBasis p hb (localizationMaxHomogeneousSubideal ht hinv P0) hPtS C.W _ hCres hRS
  have hpb := (logCoordPBasisTaylorIntegral_of_frobeniusFinite k p K' (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv P0) hPtS C).2.1
  have hy0 : ∀ j, C.y j ≠ 0 := fun j => by
    have := ne_zero_of_isPBasis _ (logCoordinates C.e C.y C.W) (by rw [ringExpChar.eq K' p] at hpb; exact hpb)
      (Sum.inr (Sum.inl j))
    simpa [logCoordinates] using this
  obtain ⟨Gs, hGs1, hGs2⟩ := TorificChartData.WeightSpaceCharacterSpan.exists_finset_nonUnits_subset_spanIn_characterMonomial ht hinv hP0 hE hgE C hLogMonomialNonunitIff (ν := ν)
  have hQR : ∀ x ∈ extendedMonoid C.Q C.c, characterMonomial C.e C.y ν x ∈ R' := fun x hx =>
    TorificChartData.WeightSpaceCharacterSpan.characterMonomial_mem hb hG ht htop hinv hR hP0 hpU hE hgE C hLogMonomialNonunitIff hey' hyy' hν hx
  have hGensNonunitMonomial : ∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c ∧ characterMonomial C.e C.y ν x ∈ R' ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R' (characterMonomial C.e C.y ν x) := fun x hx =>
    ⟨(hGs1 x hx).1, hQR x (hGs1 x hx).1, fun h =>
      (TorificChartData.WeightSpaceCharacterSpan.characterMonomial_mem_nonUnits hb hG ht htop hinv hR hP0 hpU hE hgE C hLogMonomialNonunitIff hey' hyy' hν hy0 (hGs1 x hx).1
        (hGs1 x hx).2).2 (LaurentEvaluation.isUnitIn_mono hleS h)⟩
  have hNU : ∀ l f, f ∈ R' → ¬ Desingularization.LogRegularModels.IsUnitIn R' f → HasPowerWeight i μ l f → f ∈ Submodule.span (weightZeroSubalgebra i R')
      {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b} :=
    fun l f hf hfU hw => TorificChartData.WeightSpaceCharacterSpan.mem_span_characterMonomial_mul_weightSpace hb hG ht htop hinv hR hP0 hpU C hν hwe hwy hνw hGs2 hf hfU hw
  have hstep : ∀ l f, f ∈ weightSpace i μ R' l → f ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b} := by
    intro l f hf
    by_cases hfU : Desingularization.LogRegularModels.IsUnitIn R' f
    · exact Submodule.mem_sup_left (TorificChartData.WeightSpaceCharacterSpan.mem_characterSpan_of_isUnitIn ht hinv C hν hνw hL hfU hf.2)
    · exact Submodule.mem_sup_right (hNU l f hf.1 hfU hf.2)
  have hfg : ∀ l, (weightSpace i μ R' l).FG := fun l => weightSpace_fg hb hG hGL ht htop hM hE hinv hu hR l
  have hspan := TorificChartData.WeightSpaceCharacterSpan.weightSpace_le_characterSpan hb ht hlocR' hle hM hu C hν hy0 hwe hwy hνw Gs hGensNonunitMonomial hstep hfg
  obtain ⟨a₀, ha₀, hunit, hrad⟩ := C.bdry
  obtain ⟨m₁, hm1Q, hm1y, hm1w⟩ := TorificChartData.WeightSpaceCharacterSpan.exists_mem_extendedMonoid_linearWeight_eq_one hb hG ht htop hinv hR hP0 hpU hE hgE C hMonomialIsUnitMulLogMonomial hμE hgμ hL hwe wy
  have hdim : HasPDegree (ringExpChar K) K (C.r + C.c + d) := by
    refine TorificChartData.ResidueFieldPBasis.hasPDegree_of_hasPDegree_succ_of_transcendental p i μ ht htop (E.comap i) hchart0 _ ?_
    have h1 := C.dim
    rw [hCd, ← add_assoc] at h1
    exact h1
  refine ⟨{
    r := C.r
    c := C.c
    d := d
    Q := C.Q
    a₀ := a₀
    wt := linearWeight we wy lam
    q := q
    m₁ := m₁
    χ := characterMonomial C.e C.y ν
    W := W
    fg := C.fg
    sat := C.sat
    gen := C.gen
    a0_mem := ha₀
    unit := hunit
    hq := ?_
    hm := ⟨hm1Q, hm1y, hm1w⟩
    char := ⟨characterMonomial_zero C.e C.y ν, characterMonomial_add C.e C.y ν hy0 hν.2.1⟩
    hwt := hasPowerWeight_characterMonomial C.e C.y ν hμ hwe hwy hνw
    mem := hQR
    nonU := ?_
    span := fun l f hf hw => hspan l ⟨hf, hw⟩
    maxl := fun f hf => TorificChartData.WeightSpaceCharacterSpan.map_mem_spanIn_characterMonomial_of_mem_nonUnits ht C hν hy0 hνw Gs hGensNonunitMonomial hNU hspan hQR hf
    res := by rw [ringExpChar.eq K p]; exact hWres
    dim := hdim
    bdry := ?_ }⟩
  · simp only [linearWeight_apply]; simp; linarith
  · intro x hx hw0 hx0
    by_cases h : x.1 ≠ 0 ∨ x.2.1 ≠ 0
    · intro hU
      exact (TorificChartData.WeightSpaceCharacterSpan.characterMonomial_mem_nonUnits hb hG ht htop hinv hR hP0 hpU hE hgE C hLogMonomialNonunitIff hey' hyy' hν hy0 hx h).2
        (LaurentEvaluation.isUnitIn_mono hleS hU)
    · push Not at h
      obtain ⟨h1, h2⟩ := h
      have h3 : x.2.2 * lam = 0 := by simpa [linearWeight_apply, h1, h2] using hw0
      have h4 : x.2.2 = 0 := (mul_eq_zero.1 h3).resolve_right hlam0
      exact absurd (Prod.ext h1 (Prod.ext h2 h4)) hx0
  · rw [characterMonomial_eq_laurentMonomial]
    exact TorificChartData.WeightSpaceCharacterSpan.radical_eq_radical_laurentMonomial hb hG ht htop hinv hR hP0 hpU hE hgE C hLogMonomialNonunitIff hey' ha₀ hrad

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

end HomogeneousLogCoordinatesExist

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

universe u

section
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem invariantPartIsLogChart : InvariantPartIsLogChart k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact @Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.invariantPartIsLogChart k _ _ (ringExpChar k) _ _

theorem homogeneousLogCoordinatesExist_of_existsHomogeneousLogCoord (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) : HomogeneousLogCoordinatesExist k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact @Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.homogeneousLogCoordinatesExist_of_existsHomogeneousLogCoord k _ _ (ringExpChar k) _ _ hExistsHomogeneousLogCoord

theorem torusBlowupGood_of_existsHomogeneousLogCoord (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) : TorusBlowupGood k :=
  torusBlowupGood_of_invariantPartIsLogChart k (homogeneousLogCoordinatesExist_of_existsHomogeneousLogCoord k hExistsHomogeneousLogCoord) (invariantPartIsLogChart k)

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties
