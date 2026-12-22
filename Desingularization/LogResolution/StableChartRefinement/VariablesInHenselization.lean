module

public import Desingularization.LogResolution.StableChartRefinement.LocalHenselization
public import Desingularization.LogResolution.StableChartRefinement.StabilityHypotheses
public import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
public import Desingularization.LogResolution.StableChartRefinement.AdjoinTuple

@[expose] public section

section StableToricRefinementOfNormBound

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isFull_adjoinTuple_gaussVars [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y) : IsFull (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
  have hu : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] :=
    isGaussTuple_of_le le_sup_left (Desingularization.LogResolution.PushedBall.ChartDynamics.GaussBaseField.isGaussTuple_of_append_left Y.gauss)
  have h1 := X.isFull_adjoinTuple (fun i => by fin_cases i; exact Y.ru_pos) hu
  have hle : adjoinTuple K ![Y.u] ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans (Desingularization.LogResolution.PushedBall.ChartDynamics.GaussBaseField.adjoinTuple_le (le_sup_left.trans le_sup_left) fun i => ?_) le_sup_left
    fin_cases i
    simpa using Desingularization.LogResolution.PushedBall.ChartDynamics.GaussBaseField.mem_adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))
      (Fin.castAdd _ 0)
  exact (isFull_iff_isFull_adjoinTuple (X.vff.1.adjoinTuple norm_algebraMap_eq_one_of_ne_zero ![Y.u]).1 (fun i => (Z.r_mem i).1)
    (isGaussTuple_of_le hle Z.gauss)).1 h1

theorem stableToricRefinementExists_of_monomialNormBound (hStableToricRefinementOfBallBound : ExistsStableRefinementOfFull k Ω (normValuation Ω)) (hStabilityCriteria : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hJ : MonomialNormBoundFamilies (X := X) (Y := Y)) (hT : MonomialNormBoundTori (X := X) (Y := Y)) :
    ChartDynamics.StableToricRefinementExists (X := X) (Y := Y) := by
  classical
  intro Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk hGa hpr hch J hJ1 hT1 R₀ A₀ hBI hDen hA₀ hMo hC2
  have hH : StabilityHypotheses Z D J R₀ A₀ :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsm, hti, hB, hC, hA, hk, hGa, hpr, hch, hJ1, hT1, hBI, hDen,
      hA₀, hMo, hC2⟩
  obtain ⟨S, hS⟩ := exists_subalgebra_eq_localHenselization hP1 hLF _ R₀ a hGa hBI.1
  let PJ : Fin n → Prop := fun t => t ∈ J ∧ ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) ∧ g Y.u = Y.u ∧ ∀ i, g (Z.b i) = Z.b i
  let val : (Fin (Z.m + 1) → Option (Fin N)) → Fin (Z.m + 1) → Ω := fun q i =>
    match q i with
    | none => ChartDynamics.allGaussVars Z i
    | some l => ChartDynamics.allGaussVars Z i * (1 + a l)
  let PT : (Fin (Z.m + 1) → Option (Fin N)) → Prop := fun q => ∃ g : Ω ≃ₐ[k] Ω,
    IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g ∧ ∀ i, g (ChartDynamics.allGaussVars Z i) = val q i
  let rep : {t // PJ t} ⊕ {q // PT q} → Ω ≃ₐ[k] Ω :=
    Sum.elim (fun t => Classical.choose t.2.2) (fun q => Classical.choose q.2)
  have repJ : ∀ t : {t // PJ t}, (∀ y, ‖rep (Sum.inl t) y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinTuple K a, rep (Sum.inl t) f = (FF t.1).g f) ∧ rep (Sum.inl t) Y.u = Y.u ∧
      ∀ i, rep (Sum.inl t) (Z.b i) = Z.b i := fun t => Classical.choose_spec t.2.2
  have repT : ∀ q : {q // PT q}, IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a (rep (Sum.inr q)) ∧
      ∀ i, rep (Sum.inr q) (ChartDynamics.allGaussVars Z i) = val q.1 i := fun q => Classical.choose_spec q.2
  have repIso : ∀ i, (∀ z, ‖rep i z‖ = ‖z‖) ∧ ∀ j, rep i (a j) = a j := by
    rintro (t | q)
    · obtain ⟨hi, hg, -, -⟩ := repJ t
      refine ⟨hi, fun j => ?_⟩
      rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨j, rfl⟩)),
        (FF t.1).apply_param_eq]
    · exact ⟨(repT q).1.1, (repT q).1.2.1⟩
  have repL : ∀ i, IsUniformlyNearId κg (rep i) := by
    rintro (t | q)
    · exact (FF t.1).isUniformlyNearId_toAlgEquiv.congr fun c hc =>
        (repJ t).2.1 c ((le_sup_left : K ≤ adjoinTuple K a) (X.mem_of_mem_ground c hc))
    · exact isUniformlyNearId_of_forall_eq fun c hc => (repT q).1.2.2.1 c (X.mem_of_mem_ground c hc)
  have hRepMonomialNormBound : ∀ i, MonomialNormBound R₀ A₀ S (rep i) ∧ MonomialNormBound R₀ A₀ S (rep i).symm := by
    rintro (t | q)
    · obtain ⟨hi, hg, hu, hb⟩ := repJ t
      exact hJ Z D J R₀ A₀ hH S hS t.1 t.2.1 _ hi hg hu hb
    · exact hT Z D J R₀ A₀ hH S hS _ (repT q).1
  let e := Fintype.equivFin ({t // PJ t} ⊕ {q // PT q})
  obtain ⟨R₀', hTR, hall⟩ := hStableToricRefinementOfBallBound κg _ R₀ hBI.1 (isFull_adjoinTuple_gaussVars Z) A₀ N a S _ (fun j => rep (e.symm j)) hGa
    hDen hS
    (fun j => ⟨fun z => by
      change ‖rep (e.symm j) z‖₊ = ‖z‖₊
      exact NNReal.eq ((repIso (e.symm j)).1 z), (repIso (e.symm j)).2, repL _⟩)
    (fun j h hh => by
      rcases hh with rfl | rfl
      · exact (hRepMonomialNormBound (e.symm j)).1
      · exact (hRepMonomialNormBound (e.symm j)).2)
  have stabRep : ∀ R₀'' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (R₀'' = R₀' ∨ IsToricRefinement R₀' R₀'') →
      ∀ i, MapsCenterToHenselization κg R₀'' a (rep i) := by
    intro R₀'' hR i
    have hst := hall R₀'' hR (e i)
    simp only [Equiv.symm_apply_apply] at hst
    have hG' : R₀'.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hBI.1 hTR.1
    have hG'' : R₀''.IsCenterOfFiniteType κg := by
      rcases hR with rfl | hR
      exacts [hG', isCenterOfFiniteType_of_isDominatedBy hG' hR.1]
    exact (hStabilityCriteria κg _ R₀'' hG'' N a (rep i) hGa (repIso i).1 (repIso i).2 (repL i)).1.mpr hst
  refine ⟨R₀', hTR, fun R₀'' hR => ⟨?_, ?_⟩⟩
  · intro t ht g hi hg hu hb
    have hPJ : PJ t := ⟨ht, g, hi, hg, hu, hb⟩
    obtain ⟨hi', hg', hu', hb'⟩ := repJ ⟨t, hPJ⟩
    exact mapsCenterToHenselization_congr R₀'' a _ g (eq_and_symm_eq_of_automorphismFamily (FF t) _ g hi' hi hg' hg Y.u Z.b hu' hu hb' hb)
      (stabRep R₀'' hR (Sum.inl ⟨t, hPJ⟩))
  · intro g hg
    have hpat : ∀ i, ∃ o : Option (Fin N), g (ChartDynamics.allGaussVars Z i) =
        (match o with
         | none => ChartDynamics.allGaussVars Z i
         | some l => ChartDynamics.allGaussVars Z i * (1 + a l)) := by
      intro i
      have hmem : ChartDynamics.allGaussVars Z i ∈ insert Y.u (Set.range Z.b) := by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Set.mem_insert _ _
        · simp only [ChartDynamics.allGaussVars, Fin.cons_succ]
          exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
      rcases hg.2.2.2 _ hmem with h0 | ⟨l, hl⟩
      · exact ⟨none, h0⟩
      · exact ⟨some l, hl⟩
    choose q hq using hpat
    have hPT : PT q := ⟨g, hg, hq⟩
    obtain ⟨hg', hv'⟩ := repT ⟨q, hPT⟩
    have hsame : ∀ i, rep (Sum.inr ⟨q, hPT⟩) (ChartDynamics.allGaussVars Z i) = g (ChartDynamics.allGaussVars Z i) :=
      fun i => (hv' i).trans (hq i).symm
    refine mapsCenterToHenselization_congr R₀'' a _ g (eq_and_symm_eq_of_isTorusAction Y.u Z.b _ g hg' hg ?_ ?_)
      (stabRep R₀'' hR (Sum.inr ⟨q, hPT⟩))
    · simpa [ChartDynamics.allGaussVars] using hsame 0
    · intro j
      simpa [ChartDynamics.allGaussVars] using hsame j.succ

end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end StableToricRefinementOfNormBound

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def VarsMemHenselization : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ i, ChartDynamics.allGaussVars Z i ∈ localHenselization κg (normValuation Ω) R₀.R

def PreservesBallNormsFamilies : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra k Ω, (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  (S₀ : Set Ω) = localHenselization κg (normValuation Ω) R₀.R →
  ∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → g Y.u = Y.u →
    (∀ i, g (Z.b i) = Z.b i) → PreservesBallNorms R₀ A₀ S S₀ g ∧ PreservesBallNorms R₀ A₀ S S₀ g.symm

def PreservesBallNormsTori : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S S₀ : Subalgebra k Ω, (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)) →
  (S₀ : Set Ω) = localHenselization κg (normValuation Ω) R₀.R →
  ∀ g, IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → PreservesBallNorms R₀ A₀ S S₀ g ∧ PreservesBallNorms R₀ A₀ S S₀ g.symm

theorem monomialNormBoundFamilies_of_preservesBallNorms (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hB : PreservesBallNormsFamilies (X := X) (Y := Y)) :
    MonomialNormBoundFamilies (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS t ht g hi hg hu hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBI, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF κg _ R₀ hBI.1
  have hVS : ∀ i, ChartDynamics.allGaussVars Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]; exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_and_symm_map_mem_of_automorphismFamily Z R₀ A₀ S hS hA₀ hC2 hVS t g hi hg hu hb
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  exact ⟨monomialNormBound_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, monomialNormBound_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem monomialNormBoundTori_of_preservesBallNorms (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hB : PreservesBallNormsTori (X := X) (Y := Y)) :
    MonomialNormBoundTori (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S hS g hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, -, -, hBI, hDen, hA₀, -, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF κg _ R₀ hBI.1
  have hVS : ∀ i, ChartDynamics.allGaussVars Z i ∈ S := fun i => by
    rw [← SetLike.mem_coe, hS]; exact localHenselization_mono _ le_sup_left (hV Z D J R₀ A₀ hH i)
  obtain ⟨m1, m2⟩ := map_mem_and_symm_map_mem_of_isTorusAction Z R₀ A₀ S hS hA₀ hC2 hGa hVS g hg
  obtain ⟨b1, b2⟩ := hB Z D J R₀ A₀ hH S S₀ hS hS₀ g hg
  exact ⟨monomialNormBound_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g m1 b1, monomialNormBound_of_preservesBallNorms R₀ A₀ S S₀ hDen.1 hRS₀ g.symm m2 b2⟩

theorem stableToricRefinementExists_of_varsMemHenselization (hStableToricRefinementOfBallBound : ExistsStableRefinementOfFull k Ω (normValuation Ω)) (hStabilityCriteriaHold : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y)) (hBallNormTransferFamilies : PreservesBallNormsFamilies (X := X) (Y := Y))
    (hBT : PreservesBallNormsTori (X := X) (Y := Y)) : ChartDynamics.StableToricRefinementExists (X := X) (Y := Y) :=
  stableToricRefinementExists_of_monomialNormBound hStableToricRefinementOfBallBound hStabilityCriteriaHold hP1 hLF (monomialNormBoundFamilies_of_preservesBallNorms hLF hV hBallNormTransferFamilies) (monomialNormBoundTori_of_preservesBallNorms hLF hV hBT)

end StableToricRefinement
end Desingularization.LogResolution.PushedBall
