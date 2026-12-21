module

public import Desingularization.LogResolution.AdditivePolynomials.ResiduallyFreeAction
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed

@[expose] public section

section InvariantRingHom

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def ofSubfieldHom : U.K' →+* U.AA where
  toFun := ofSubfield U
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma norm_baseCoords_le_one (m : Fin j) : ‖((U.u m : U.K') : P)‖ ≤ 1 := by
  have hp := (Fact.out : p.Prime).pos
  exact (U.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 m

variable (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)
  (hiso : ∀ δ ∈ E, IsIsometry U δ) (hm : ∀ δ ∈ E, IsCloseToIdentityOnSubfield U δ)
include hiso hm

theorem exists_invariant_ringHom_of_automorphismSum_eq_one (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p) {χ : U.AA} (hχ1 : ‖(χ : P)‖ ≤ 1)
    (hχ : automorphismSum U E hE χ = 1) : ∃ φ : U.K' →+* U.AA, (∀ δ ∈ E, ∀ g, δ (φ g) = φ g) ∧
      ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ g : U.K', ‖(φ g : P) - g‖ ≤ c * ‖(g : P)‖ := by
  classical
  haveI : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete U.big.sph
  haveI : CompleteSpace U.AA := U.aff.2.1.completeSpace_coe
  obtain ⟨c, hc0, hc1, hc⟩ := exists_uniform_constant_of_isCloseToIdentityOnSubfield U (automorphismFinset U E hE) (fun δ hδ => hm δ ((mem_automorphismFinset U E hE).1 hδ))
  have hι0 : ∀ x, ‖ofSubfieldHom U x‖ ≤ ‖x‖ := fun x => le_rfl
  obtain ⟨-, hdisp⟩ := hUU ↥U.K' (Fin j) U.u U.opb ↥U.AA (ofSubfieldHom U) hι0
  obtain ⟨T, hT, -⟩ := hTay ↥U.K' (Fin j) U.u U.opb
  let z : Fin j → U.AA := fun m => automorphismSum U E hE (χ * ofSubfieldHom U (U.u m)) - ofSubfieldHom U (U.u m)
  have hz : ∀ m, ‖z m‖ ≤ c := by
    intro m
    have e : z m = ∑ δ ∈ automorphismFinset U E hE, δ χ * (δ (ofSubfieldHom U (U.u m)) - ofSubfieldHom U (U.u m)) := by
      calc z m = ∑ δ ∈ automorphismFinset U E hE, δ χ * δ (ofSubfieldHom U (U.u m)) -
            ∑ δ ∈ automorphismFinset U E hE, δ χ * ofSubfieldHom U (U.u m) := by
            simp only [z, automorphismSum, map_mul]
            congr 1
            rw [← Finset.sum_mul]
            change _ = automorphismSum U E hE χ * _
            rw [hχ, one_mul]
        _ = _ := by rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
    rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg _ _ hc0 fun δ hδ => ?_
    change ‖((δ χ * (δ (ofSubfieldHom U (U.u m)) - ofSubfieldHom U (U.u m)) : U.AA) : P)‖ ≤ c
    push_cast
    rw [norm_mul, hiso δ ((mem_automorphismFinset U E hE).1 hδ)]
    have h2 := (hc δ hδ (ofSubfieldHom U (U.u m)) (U.u m).2).2
    calc ‖(χ : P)‖ * ‖((δ (ofSubfieldHom U (U.u m)) : U.AA) : P) - ((ofSubfieldHom U (U.u m) : U.AA) : P)‖
        ≤ 1 * (c * 1) := mul_le_mul hχ1 (h2.trans (mul_le_mul_of_nonneg_left (norm_baseCoords_le_one U m) hc0))
          (norm_nonneg _) zero_le_one
      _ = c := by ring
  obtain ⟨φ, hφu, hφc, -⟩ := hdisp inferInstance T hT z c hc0 hc1 hz
  have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := by
    intro x
    have e : φ x = ofSubfieldHom U x + (φ x - ofSubfieldHom U x) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    exact (hφc x).trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
  obtain ⟨huniq, -⟩ := hUU ↥U.K' (Fin j) U.u U.opb ↥U.AA φ hφle
  refine ⟨φ, fun δ hδ => ?_, c, hc0, hc1, fun g => hφc g⟩
  have hδE : δ ∈ automorphismFinset U E hE := (mem_automorphismFinset U E hE).2 hδ
  have key := huniq ((δ : U.AA →+* U.AA).comp φ) c hc1 (by
    intro x
    change ‖δ (φ x) - φ x‖ ≤ c * ‖x‖
    have e : δ (φ x) - φ x = δ (φ x - ofSubfieldHom U x) + (δ (ofSubfieldHom U x) - ofSubfieldHom U x) + -(φ x - ofSubfieldHom U x) := by
      rw [map_sub]; ring
    rw [e]
    have h1 : ‖δ (φ x - ofSubfieldHom U x)‖ ≤ c * ‖x‖ := by
      change ‖((δ (φ x - ofSubfieldHom U x) : U.AA) : P)‖ ≤ _
      rw [hiso δ hδ]; exact hφc x
    have h2 : ‖δ (ofSubfieldHom U x) - ofSubfieldHom U x‖ ≤ c * ‖x‖ := (hc δ hδE (ofSubfieldHom U x) x.2).2
    have h3 : ‖-(φ x - ofSubfieldHom U x)‖ ≤ c * ‖x‖ := by rw [norm_neg]; exact hφc x
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)) (by
    intro m
    change δ (φ (U.u m)) = φ (U.u m)
    have : φ (U.u m) = automorphismSum U E hE (χ * ofSubfieldHom U (U.u m)) := by rw [hφu m]; simp [z]
    rw [this, apply_automorphismSum_of_mem U E hE hδ])
  intro g
  exact RingHom.congr_fun key g

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end InvariantRingHom

section OrbitCharpoly

open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (E : Subgroup (U.AA ≃+* U.AA))

def invariantSubring : Subring P where
  carrier := {y | ∃ h : y ∈ U.AA, ∀ δ ∈ E, δ ⟨y, h⟩ = ⟨y, h⟩}
  mul_mem' {a b} ha hb := ⟨U.AA.mul_mem ha.1 hb.1, fun δ hδ => by
    obtain ⟨ha', ha⟩ := ha; obtain ⟨hb', hb⟩ := hb
    have e : (⟨a * b, U.AA.mul_mem ha' hb'⟩ : U.AA) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
    rw [e, map_mul, ha δ hδ, hb δ hδ]⟩
  one_mem' := ⟨U.AA.one_mem, fun δ _ => map_one δ⟩
  add_mem' {a b} ha hb := ⟨U.AA.add_mem ha.1 hb.1, fun δ hδ => by
    obtain ⟨ha', ha⟩ := ha; obtain ⟨hb', hb⟩ := hb
    have e : (⟨a + b, U.AA.add_mem ha' hb'⟩ : U.AA) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
    rw [e, map_add, ha δ hδ, hb δ hδ]⟩
  zero_mem' := ⟨U.AA.zero_mem, fun δ _ => map_zero δ⟩
  neg_mem' {a} ha := ⟨U.AA.neg_mem ha.1, fun δ hδ => by
    obtain ⟨ha', ha⟩ := ha
    have e : (⟨-a, U.AA.neg_mem ha'⟩ : U.AA) = -⟨a, ha'⟩ := rfl
    rw [e, map_neg, ha δ hδ]⟩

lemma mem_invariantSubring_iff (y : U.AA) : (y : P) ∈ invariantSubring U E ↔ ∀ δ ∈ E, δ y = y :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩

lemma invariantSubring_le_adjoinRangeClosure : invariantSubring U E ≤ U.AA := fun _ h => h.1

variable (hE : (E : Set (U.AA ≃+* U.AA)).Finite) (hiso : ∀ δ ∈ E, IsIsometry U δ)
include hiso

lemma isClosed_invariantSubring : IsClosed (invariantSubring U E : Set P) := by
  have hc : ∀ δ ∈ E, Continuous (δ : U.AA → U.AA) := fun δ hδ =>
    (AddMonoidHomClass.isometry_of_norm δ (fun y => hiso δ hδ y)).continuous
  have hS : IsClosed {y : U.AA | ∀ δ ∈ E, δ y = y} := by
    have : {y : U.AA | ∀ δ ∈ E, δ y = y} = ⋂ δ ∈ E, {y | δ y = y} := by ext; simp
    rw [this]
    exact isClosed_biInter fun δ hδ => isClosed_eq (hc δ hδ) continuous_id
  have e : (invariantSubring U E : Set P) = Subtype.val '' {y : U.AA | ∀ δ ∈ E, δ y = y} := by
    ext y
    constructor
    · rintro ⟨h, hy⟩; exact ⟨⟨y, h⟩, hy, rfl⟩
    · rintro ⟨y', hy', rfl⟩; exact (mem_invariantSubring_iff U E y').2 hy'
  rw [e]
  exact U.aff.2.1.isClosedEmbedding_subtypeVal.isClosedMap _ hS

def orbitCharpoly (y : unitBall U) : Polynomial (unitBall U) :=
  @Finset.prod _ _ _ (@Finset.univ E hE.fintype) fun δ => Polynomial.X - Polynomial.C (unitBallMap U δ (hiso δ δ.2) y)

lemma orbitCharpoly_monic (y : unitBall U) : (orbitCharpoly U E hE hiso y).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

lemma orbitCharpoly_eval_self (y : unitBall U) : (orbitCharpoly U E hE hiso y).eval y = 0 := by
  letI := hE.fintype
  rw [orbitCharpoly, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : E))
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  rfl

lemma orbitCharpoly_map_unitBallMap {ε : U.AA ≃+* U.AA} (hε : ε ∈ E) (y : unitBall U) :
    (orbitCharpoly U E hE hiso y).map (unitBallMap U ε (hiso ε hε)) = orbitCharpoly U E hE hiso y := by
  letI := hE.fintype
  simp only [orbitCharpoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine Fintype.prod_equiv (Equiv.mulLeft (⟨ε, hε⟩ : E)) _ _ fun δ => ?_
  congr 2

lemma unitBallMap_orbitCharpoly_coeff {ε : U.AA ≃+* U.AA} (hε : ε ∈ E) (y : unitBall U) (i : ℕ) :
    unitBallMap U ε (hiso ε hε) ((orbitCharpoly U E hE hiso y).coeff i) = (orbitCharpoly U E hE hiso y).coeff i := by
  rw [← Polynomial.coeff_map, orbitCharpoly_map_unitBallMap]

lemma orbitCharpoly_coeff_mem_invariantSubring (y : unitBall U) (i : ℕ) : (((orbitCharpoly U E hE hiso y).coeff i : unitBall U) : P) ∈ invariantSubring U E := by
  refine ⟨((orbitCharpoly U E hE hiso y).coeff i).2.1, fun ε hε => ?_⟩
  have := congrArg Subtype.val (unitBallMap_orbitCharpoly_coeff U E hE hiso hε y i)
  exact Subtype.ext this

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end

end OrbitCharpoly
