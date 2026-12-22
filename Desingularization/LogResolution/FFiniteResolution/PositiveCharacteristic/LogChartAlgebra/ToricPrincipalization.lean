module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties

@[expose] public section

section NormalizedBlowupUnitIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isAffineChart_mem_spec {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA, Set.subset_biUnion_of_mem (u := fun A => spec A) hA⟩

theorem isPoint_of_mem {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) {R : Subalgebra k K} (hR : R ∈ V) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := exists_isAffineChart_mem_spec hV hR
  exact ⟨A, hA, hRA⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 hx

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {(1:K)} = (R : Set K) := by
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem apply_subset_of_isCoherentIdeal {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isAffineChart_mem_spec hW hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAW
  rw [hS R hRA]
  exact spanIn_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

theorem pullback_subset {X : BirationalSpace k K} {J : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hJ : IsCoherentIdeal X J) (R : Subalgebra k K) :
    pullback X J R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (apply_subset_of_isCoherentIdeal hX hJ hR₀ hf)

theorem one_mem_monomials {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    (1 : K) ∈ monomials (pullback X π₀) R := by
  refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨pullback_subset hX hπ R hf, 1, ?_⟩⟩
  rw [spanIn_singleton_one, pow_one]
  exact pullback_subset hX hπ R hf

theorem isCoherentIdeal_unitIdeal (W : BirationalSpace k K) : IsCoherentIdeal W (unitIdeal : IdealSheaf k K) := by
  intro A _ _
  refine ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩, fun R _ => (spanIn_singleton_one R).symm⟩
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact A.one_mem

theorem mem_spanIn_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1:K) ∈ spanIn R S) {x : K} (hx : x ∈ R) :
    x ∈ spanIn R S := by
  have : x = (⟨x, hx⟩ : R) • (1:K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ h1

theorem isMonomialIdeal_unitIdeal {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    IsMonomialIdeal (pullback X π₀) unitIdeal R := by
  apply Set.Subset.antisymm
  · intro x hx
    have h1 : (1:K) ∈ spanIn R ((unitIdeal : IdealSheaf k K) R ∩ monomials (pullback X π₀) R) :=
      Submodule.subset_span (show (1:K) ∈ (unitIdeal : IdealSheaf k K) R ∩ monomials (pullback X π₀) R from ⟨R.one_mem, one_mem_monomials hX hπ R⟩)
    exact mem_spanIn_of_one_mem h1 hx
  · exact spanIn_subset (fun x hx => hx.1)

theorem normalizedBlowupChart_one_one (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsPoint R) : normalizedBlowupChart R {(1:K)} 1 = R := by
  have hn : IsNormal R := (hB.pt hR).2.1
  have h1 : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / 1) '' {(1:K)}) = R := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact hx
      · rw [Set.mem_singleton_iff.mp hy]
        show (1:K) / 1 ∈ R
        rw [div_one]
        exact R.one_mem
    · intro x hx
      exact Algebra.subset_adjoin (Or.inl hx)
  unfold normalizedBlowupChart GlobalPresentations.normalization
  rw [h1]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    exact hn x hx
  · intro x hx
    apply Algebra.subset_adjoin
    show IsIntegral R x
    have := isIntegral_algebraMap (R := R) (A := K) (x := ⟨x, hx⟩)
    simpa using this

theorem normalizedBlowup_unitIdeal (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) :
    normalizedBlowup V (unitIdeal : IdealSheaf k K) = V := by
  ext R'
  constructor
  · intro h
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := id h
    have hRpt : IsPoint R := isPoint_of_mem hV hR
    obtain ⟨s, hs, -, hspec⟩ := (hN.at_pt hV (isCoherentIdeal_unitIdeal V) hR (S := {(1:K)}) (spanIn_singleton_one R).symm).mp ⟨h, hdom.1⟩
    rw [Set.mem_singleton_iff.mp hs, normalizedBlowupChart_one_one hB hRpt] at hspec
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hspec).1
    have hRl : IsLocalSubalgebra R := (hB.pt hRpt).1
    obtain ⟨R₀, -, huniq⟩ := hB.centre hloc hdom.1
    have e1 := huniq R' ⟨hspec, le_rfl, subset_rfl⟩
    have e2 := huniq R ⟨hB.self hRl, hdom⟩
    rw [e1, ← e2]
    exact hR
  · intro hR
    exact (hN.of_princ hV (isCoherentIdeal_unitIdeal V) hR).mpr ⟨1, (spanIn_singleton_one R').symm⟩

theorem isLogBlowup_refl (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hπ : IsCoherentIdeal X π₀) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) : IsLogBlowup (pullback X π₀) V V :=
  ⟨unitIdeal, isCoherentIdeal_unitIdeal V, fun R _ => isMonomialIdeal_unitIdeal hX hπ R, (normalizedBlowup_unitIdeal hN hB hV).symm⟩

theorem mem_normalizedBlowup_of_one_mem (hN : NormalizedBlowupProperties k) {V : BirationalSpace k K} {J : IdealSheaf k K} (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J)
    {R : Subalgebra k K} (hR : R ∈ V) (h1 : (1:K) ∈ J R) : R ∈ normalizedBlowup V J := by
  refine (hN.of_princ hV hJ hR).mpr ⟨1, ?_⟩
  rw [spanIn_singleton_one]
  apply Set.Subset.antisymm (apply_subset_of_isCoherentIdeal hV hJ hR)
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isAffineChart_mem_spec hV hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAW
  rw [hS R hRA] at h1 ⊢
  intro x hx
  exact mem_spanIn_of_one_mem h1 hx

theorem exists_dominates_of_mem_normalizedBlowup {V : BirationalSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup V J) :
    ∃ R ∈ V, Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h
  exact ⟨R, hR, hdom⟩

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) {V : BirationalSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup V J) :
    IsLocalSubalgebra R' := by
  obtain ⟨R, -, -, -, -, A, -, hA, -⟩ := h
  exact (hB.spec_iff.mp hA).1

noncomputable def orderLatticeOn (π : IdealSheaf k K) (S : Set (Subalgebra k K)) (M : Set K) : AddSubgroup (S → ℤ) :=
  AddSubgroup.closure ((fun m (ξ : S) => ord π ξ.1 m) '' M)

theorem monomialLattice_eq_orderLatticeOn (V : BirationalSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) :
    monomialLattice V π R = orderLatticeOn π (components V π R) (monomials π R) := rfl

theorem orderLatticeOn_le_of_forall_exists_ord_eq {π : IdealSheaf k K} {S : Set (Subalgebra k K)} {M M' : Set K}
    (h : ∀ m' ∈ M', ∃ m ∈ M, ∀ ξ ∈ S, ord π ξ m' = ord π ξ m) : orderLatticeOn π S M' ≤ orderLatticeOn π S M := by
  rw [orderLatticeOn, AddSubgroup.closure_le]
  rintro _ ⟨m', hm', rfl⟩
  obtain ⟨m, hm, he⟩ := h m' hm'
  have : (fun (ξ : S) => ord π ξ.1 m') = (fun (ξ : S) => ord π ξ.1 m) := funext fun ξ => he ξ.1 ξ.2
  show (fun (ξ : S) => ord π ξ.1 m') ∈ _
  rw [this]
  exact AddSubgroup.subset_closure ⟨m, hm, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups

end NormalizedBlowupUnitIdeal

section ToricDesingularization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem ord_one_eq_zero_of_isPoint (hL : LocalToricProperties k) {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀)
    {ξ : Subalgebra k K} (hξ : IsPoint ξ) (hc : IsBoundaryComponent (pullback X π₀) ξ) : ord (pullback X π₀) ξ 1 = 0 := by
  have h1 := one_mem_monomials hX hπ ξ
  refine (((hL.ordF K (pullback X π₀) ξ hξ hc).1 1 h1 1 h1).2.2.2).mpr ?_
  refine ⟨ξ.one_mem, one_ne_zero, ?_⟩
  rw [inv_one]
  exact ξ.one_mem

theorem isSimplicial_of_forall_strata (hL : LocalToricProperties k) {X : BirationalSpace k K} {π₀ : IdealSheaf k K} {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V)
    (hs : ∀ η ∈ strata V (pullback X π₀), IsSimplicial V (pullback X π₀) η) {R : Subalgebra k K} (hR : R ∈ V) :
    IsSimplicial V (pullback X π₀) R := by
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  obtain ⟨η, hηV, hRη, hηs, -, hcomp⟩ := hL.face K X π₀ V hG R hR 1 (one_mem_monomials hX hπ R)
  have hc : components V (pullback X π₀) η = components V (pullback X π₀) R := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, le_trans hRη h2, h3⟩
    · intro hξ
      exact ⟨hξ.1, (hcomp ξ hξ).mpr (ord_one_eq_zero_of_isPoint hL hX hπ (isPoint_of_mem hV hξ.1) hξ.2.2), hξ.2.2⟩
  have hS : IsSimplicial V (pullback X π₀) η := hs η ⟨hηV, hηs⟩
  unfold IsSimplicial at hS ⊢
  rw [monomialLattice_eq_orderLatticeOn] at hS ⊢
  rw [hc] at hS
  refine AddSubgroup.finiteIndex_of_le
    (H := orderLatticeOn (pullback X π₀) (components V (pullback X π₀) R) (monomials (pullback X π₀) η)) (orderLatticeOn_le_of_forall_exists_ord_eq ?_)
  intro m' hm'
  obtain ⟨m, hm, hu⟩ := (hL.gen K X π₀ V hG R hR η hηV hRη).2 m' hm'
  refine ⟨m, hm, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ components V (pullback X π₀) η := by rw [hc]; exact hξ
  have hη : η ≤ ξ := hξ'.2.1
  have hu' : IsUnitIn ξ (m' / m) := ⟨hη hu.1, hu.2.1, hη hu.2.2⟩
  have hm0 : m ≠ 0 := hm.2.1
  have key := (hL.ordF K (pullback X π₀) ξ (isPoint_of_mem hV hξ.1) hξ.2.2).2 (m' / m) hu' m
  rwa [div_mul_cancel₀ m' hm0] at key

theorem isSimplicial_of_minimalNonSimplicialStrata_eq_empty {V : BirationalSpace k K} {π : IdealSheaf k K} (hfin : (strata V π).Finite)
    (h0 : minimalNonSimplicialStrata V π = ∅) : ∀ η ∈ strata V π, IsSimplicial V π η := by
  by_contra hne
  push Not at hne
  have hNf : {η | η ∈ strata V π ∧ ¬ IsSimplicial V π η}.Finite := hfin.subset (fun η h => h.1)
  obtain ⟨η, hη⟩ := hNf.exists_maximal (by obtain ⟨η, h1, h2⟩ := hne; exact ⟨η, h1, h2⟩)
  have hmem : η ∈ minimalNonSimplicialStrata V π := ⟨hη.prop.1, hη.prop.2, fun ρ hρ hle hne' => by
    by_contra hs
    exact hne' (le_antisymm (hη.2 ⟨hρ, hs⟩ hle) hle)⟩
  rw [h0] at hmem
  exact hmem

theorem exists_isLogBlowup_minimalNonSimplicialStrata_eq_empty (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hC : LogBlowupTransitive k) (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k)
    {X : BirationalSpace k K} {π₀ : IdealSheaf k K} :
    ∀ n : ℕ, ∀ V : BirationalSpace k K, (minimalNonSimplicialStrata V (pullback X π₀)).ncard = n → IsGoodOver X π₀ V →
      ∃ V₁, IsLogBlowup (pullback X π₀) V V₁ ∧ IsGoodOver X π₀ V₁ ∧ minimalNonSimplicialStrata V₁ (pullback X π₀) = ∅ ∧
        ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback X π₀) R → R ∈ V₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hn hG
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  by_cases h0 : (minimalNonSimplicialStrata V (pullback X π₀)).Nonempty
  · obtain ⟨J, hJ, hJm, hG', hlt, hsnc⟩ := hP1 K X π₀ V hG h0
    have hfin : (minimalNonSimplicialStrata V (pullback X π₀)).Finite := (hL.strata K X π₀ V hG).subset (fun η h => h.1)
    have hlt' : (minimalNonSimplicialStrata (normalizedBlowup V J) (pullback X π₀)).ncard < n := hn ▸ Set.ncard_lt_ncard hlt hfin
    obtain ⟨V₁, hb, hG₁, he, hs⟩ := ih _ hlt' (normalizedBlowup V J) rfl hG'
    refine ⟨V₁, hC K X π₀ V (normalizedBlowup V J) V₁ hG ⟨J, hJ, hJm, rfl⟩ hb, hG₁, he,
      fun R hR hsR => hs R ?_ hsR⟩
    exact mem_normalizedBlowup_of_one_mem hN hV hJ hR (hsnc R hR hsR)
  · exact ⟨V, isLogBlowup_refl hN hB hX hπ hV, hG, Set.not_nonempty_iff_eq_empty.mp h0,
      fun R hR _ => hR⟩

theorem exists_isLogBlowup_isSimpleNormalCrossingsAt (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k) (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k)
    {X : BirationalSpace k K} {π₀ : IdealSheaf k K} :
    ∀ a : ℕ ×ₗ ℕ, ∀ V : BirationalSpace k K, multiplicityMeasure V (pullback X π₀) = a → IsGoodOver X π₀ V →
      (∀ R ∈ V, IsSimplicial V (pullback X π₀) R) →
      ∃ V', IsLogBlowup (pullback X π₀) V V' ∧ (∀ R ∈ V', IsSimpleNormalCrossingsAt (pullback X π₀) R) ∧
        ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback X π₀) R → R ∈ V' := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  intro V ha hG hS
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  by_cases h : ∃ R ∈ V, ¬ IsSimpleNormalCrossingsAt (pullback X π₀) R
  · obtain ⟨J, hJ, hJm, hG', hS', hlt, hsnc⟩ := hP2 K X π₀ V hG hS h
    have hlt' : multiplicityMeasure (normalizedBlowup V J) (pullback X π₀) < a := by rw [← ha]; exact hlt
    obtain ⟨V', hb, hs', hp⟩ := ih _ hlt' (normalizedBlowup V J) rfl hG' hS'
    exact ⟨V', hC K X π₀ V (normalizedBlowup V J) V' hG ⟨J, hJ, hJm, rfl⟩ hb, hs',
      fun R hR hsR => hp R (mem_normalizedBlowup_of_one_mem hN hV hJ hR (hsnc R hR hsR)) hsR⟩
  · push Not at h
    exact ⟨V, isLogBlowup_refl hN hB hX hπ hV, h, fun R hR _ => hR⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups

end ToricDesingularization

section ProductMonomialIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_spanIn_singleton_mul {R : Subalgebra k K} {m m' f g : K} (hf : f ∈ spanIn R {m}) (hg : g ∈ spanIn R {m'}) :
    f * g ∈ spanIn R {m * m'} := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton] at hf hg ⊢
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  refine ⟨a * b, ?_⟩
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
  ring

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ⟨(hm.2.2 hf).1, ?_⟩⟩
  obtain ⟨n, hn⟩ := (hm.2.2 hf).2
  obtain ⟨n', hn'⟩ := (hm'.2.2 hf).2
  refine ⟨n + n', ?_⟩
  rw [pow_add]
  exact mul_mem_spanIn_singleton_mul hn hn'

theorem mulIdeal_eq_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold mulIdeal spanIn
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem coe_span_spanIn (R : Subalgebra k K) (S : Set K) :
    ((Submodule.span R (spanIn R S) : Submodule R K) : Set K) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem isMonomialIdeal_mulIdeal {π I J : IdealSheaf k K} {R : Subalgebra k K} (hI : IsMonomialIdeal π I R) (hJ : IsMonomialIdeal π J R) :
    IsMonomialIdeal π (mulIdeal I J) R := by
  unfold IsMonomialIdeal
  apply Set.Subset.antisymm
  · intro f hf
    rw [mulIdeal_eq_span_mul] at hf
    have hle : Submodule.span R (I R) * Submodule.span R (J R) ≤
        Submodule.span R (mulIdeal I J R ∩ monomials π R) := by
      rw [Submodule.span_mul_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ spanIn R (I R ∩ monomials π R) := by rw [← hI]; exact ha
      have hb' : b ∈ spanIn R (J R ∩ monomials π R) := by rw [← hJ]; exact hb
      have hmul : Submodule.span R (I R ∩ monomials π R) * Submodule.span R (J R ∩ monomials π R) ≤
          Submodule.span R (mulIdeal I J R ∩ monomials π R) := by
        rw [Submodule.span_mul_span]
        apply Submodule.span_mono
        rintro _ ⟨a₀, ha₀, b₀, hb₀, rfl⟩
        exact ⟨Submodule.subset_span ⟨a₀, ha₀.1, b₀, hb₀.1, rfl⟩, mul_mem_monomials ha₀.2 hb₀.2⟩
      exact hmul (Submodule.mul_mem_mul ha' hb')
    exact hle hf
  · unfold spanIn
    intro f hf
    have : Submodule.span R (mulIdeal I J R ∩ monomials π R) ≤ Submodule.span R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b} :=
      Submodule.span_le.mpr (fun x hx => hx.1)
    exact this hf

theorem mulIdeal_eq_spanIn_mul {I J : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (hI : I R = spanIn R {a}) (hJ : J R = spanIn R {b}) :
    mulIdeal I J R = spanIn R {a * b} := by
  rw [mulIdeal_eq_span_mul, hI, hJ]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_eq, Submodule.span_mul_span, Set.singleton_mul_singleton]

theorem eq_zero_of_mem_spanIn_zero {R : Subalgebra k K} {x : K} (h : x ∈ spanIn R {(0:K)}) : x = 0 := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton, smul_zero] at h
  obtain ⟨_, rfl⟩ := h
  rfl

theorem exists_eq_spanIn_singleton_of_span_mul_eq (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {I J : Set K}
    (hI : ((Submodule.span R I : Submodule R K) : Set K) = I) (hJ : ((Submodule.span R J : Submodule R K) : Set K) = J)
    {g : K} (hg : g ≠ 0) (h : ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K) = spanIn R {g}) :
    (∃ a, a ≠ 0 ∧ I = spanIn R {a}) ∧ (∃ b, b ≠ 0 ∧ J = spanIn R {b}) := by
  have h' : Submodule.span R I * Submodule.span R J = Submodule.span R {g} := SetLike.coe_injective h
  obtain ⟨a, ha, hae⟩ := hB.princ_factor hR hg h'
  obtain ⟨b, hb, hbe⟩ := hB.princ_factor hR hg (by rw [mul_comm]; exact h')
  refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · rw [← hI, hae]; rfl
  · rw [← hJ, hbe]; rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups

end ProductMonomialIdeal

section ToricPrincipalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toricResolution_of_starSubdivision (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) : ToricResolution k := by
  intro K _ _ X π₀ V hG
  obtain ⟨V₁, hb₁, hG₁, he, hs₁⟩ := exists_isLogBlowup_minimalNonSimplicialStrata_eq_empty hL hP1 hC hN hB _ V rfl hG
  have hst := isSimplicial_of_minimalNonSimplicialStrata_eq_empty (hL.strata K X π₀ V₁ hG₁) he
  obtain ⟨V', hb, hs, hp⟩ :=
    exists_isLogBlowup_isSimpleNormalCrossingsAt hP2 hC hN hB _ V₁ rfl hG₁ (fun R hR => isSimplicial_of_forall_strata hL hG₁ hst hR)
  exact ⟨V', hC K X π₀ V V₁ V' hG hb₁ hb, hs, fun R hR hsR => hp R (hs₁ R hR hsR) hsR⟩

def listProdIdeal (Js : List (IdealSheaf k K)) : IdealSheaf k K := Js.foldr mulIdeal unitIdeal

theorem isCoherentIdeal_listProdIdeal (hI : IdealSheafProperties k) {V : BirationalSpace k K} :
    ∀ Js : List (IdealSheaf k K), (∀ J ∈ Js, IsCoherentIdeal V J) → IsCoherentIdeal V (listProdIdeal Js)
  | [], _ => isCoherentIdeal_unitIdeal V
  | J :: Js, h => (hI.ops (h J (List.mem_cons.2 (Or.inl rfl)))
      (isCoherentIdeal_listProdIdeal hI Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ'))))).1

theorem isMonomialIdeal_listProdIdeal {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀) {R : Subalgebra k K} :
    ∀ Js : List (IdealSheaf k K), (∀ J ∈ Js, IsMonomialIdeal (pullback X π₀) J R) → IsMonomialIdeal (pullback X π₀) (listProdIdeal Js) R
  | [], _ => isMonomialIdeal_unitIdeal hX hπ R
  | J :: Js, h => isMonomialIdeal_mulIdeal (h J (List.mem_cons.2 (Or.inl rfl)))
      (isMonomialIdeal_listProdIdeal hX hπ Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ'))))

theorem isPrincipalAt_listProdIdeal {R : Subalgebra k K} :
    ∀ Js : List (IdealSheaf k K), (∀ J ∈ Js, IsPrincipalAt J R) → IsPrincipalAt (listProdIdeal Js) R
  | [], _ => ⟨1, (spanIn_singleton_one R).symm⟩
  | J :: Js, h => by
    obtain ⟨a, ha⟩ := h J (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨b, hb⟩ := isPrincipalAt_listProdIdeal Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ')))
    exact ⟨a * b, mulIdeal_eq_spanIn_mul ha hb⟩

theorem isPrincipalAt_pullback_of_listProdIdeal (hI : IdealSheafProperties k) (hB : SubalgebraSpecProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) {S : Subalgebra k K}
    (hS : IsLocalSubalgebra S) (hdom : ∃ R ∈ V, Dominates S R) :
    ∀ Js : List (IdealSheaf k K), ∀ g : K, g ≠ 0 → pullback V (listProdIdeal Js) S = spanIn S {g} →
      ∀ J ∈ Js, IsPrincipalAt (pullback V J) S
  | [], _, _, _, J, hJ => by simp at hJ
  | J :: Js, g, hg, h, J', hJ' => by
    have e := (hI.pull_ops (I := J) (J := listProdIdeal Js) hV hS hdom).1
    rw [show listProdIdeal (J :: Js) = mulIdeal J (listProdIdeal Js) from rfl, e, mulIdeal_eq_span_mul] at h
    obtain ⟨⟨a, _, ha⟩, ⟨b, hb, hbe⟩⟩ :=
      exists_eq_spanIn_singleton_of_span_mul_eq hB hS (coe_span_spanIn S _) (coe_span_spanIn S _) hg h
    rcases List.mem_cons.1 hJ' with rfl | hmem
    · exact ⟨a, ha⟩
    · exact isPrincipalAt_pullback_of_listProdIdeal hI hB hV hS hdom Js b hb hbe J' hmem

theorem ne_zero_of_pullback_eq_spanIn {V : BirationalSpace k K} {J : IdealSheaf k K} (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {S R : Subalgebra k K}
    (hR : R ∈ V) (hdom : Dominates S R) {g : K} (h : pullback V J S = spanIn S {g}) : g ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isAffineChart_mem_spec hV hR
  obtain ⟨T, -, -, ⟨f, hfT, hf0⟩, hT⟩ := hJ A hA hAW
  have hfJ : f ∈ J R := by rw [hT R hRA]; exact Submodule.subset_span hfT
  have hfp : f ∈ pullback V J S := Submodule.subset_span ⟨R, hR, hdom, hfJ⟩
  rw [h] at hfp
  exact hf0 (eq_zero_of_mem_spanIn_zero hfp)

theorem spanIn_spanIn_of_le {R₁ R' : Subalgebra k K} (h : R₁ ≤ R') (S : Set K) :
    spanIn R' (spanIn R₁ S) = spanIn R' S := by
  apply Set.Subset.antisymm
  · have hsub : spanIn R₁ S ⊆ spanIn R' S := by
      intro x hx
      unfold spanIn at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact (Submodule.span R' S).zero_mem
      | add x y _ _ hx hy => exact (Submodule.span R' S).add_mem hx hy
      | smul a x _ hx =>
        have e : a • x = (⟨(a:K), h a.2⟩ : R') • x := by
          rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [e]
        exact (Submodule.span R' S).smul_mem _ hx
    unfold spanIn at hsub ⊢
    exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr hsub)
  · unfold spanIn
    exact SetLike.coe_subset_coe.mpr (Submodule.span_mono Submodule.subset_span)

theorem isPrincipalAt_pullback_of_dominates (hI : IdealSheafProperties k) {V V₁ : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (hV₁ : IsNormalSeparatedVariety V₁) (hO : LiesOver V₁ V)
    {J : IdealSheaf k K} {R₁ R' : Subalgebra k K} (hR₁ : R₁ ∈ V₁) (hloc : IsLocalSubalgebra R') (hdom : Dominates R' R₁)
    (hp : IsPrincipalAt (pullback V J) R₁) : IsPrincipalAt (pullback V J) R' := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨a, ?_⟩
  rw [← hI.pull_pull (J := J) hV hV₁ hO hloc ⟨R₁, hR₁, hdom⟩,
    hI.pull_at (J := pullback V J) hV₁ hR₁ hloc hdom, ha, spanIn_spanIn_of_le hdom.1]

theorem toricResolutionPrincipalizing_of_toricResolution (hT : ToricResolution k) (hL : LocalToricProperties k) (hC : LogBlowupTransitive k) (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k)
    (hI : IdealSheafProperties k) : ToricResolutionPrincipalizing k := by
  intro K _ _ X π₀ V Js hG hJs
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  have hJ₀ : IsCoherentIdeal V (listProdIdeal Js) := isCoherentIdeal_listProdIdeal hI Js (fun J hJ => (hJs J hJ).1)
  have hJ₀m : ∀ R ∈ V, IsMonomialIdeal (pullback X π₀) (listProdIdeal Js) R :=
    fun R hR => isMonomialIdeal_listProdIdeal hX hπ Js (fun J hJ => (hJs J hJ).2 R hR)
  have hG₁ : IsGoodOver X π₀ (normalizedBlowup V (listProdIdeal Js)) := hL.isGoodOver_normalizedBlowup K X π₀ V (listProdIdeal Js) hG hJ₀ hJ₀m
  have hV₁ : IsNormalSeparatedVariety (normalizedBlowup V (listProdIdeal Js)) := hG₁.2.2.1
  have hO : LiesOver (normalizedBlowup V (listProdIdeal Js)) V := fun R' h => exists_dominates_of_mem_normalizedBlowup h
  have hpr₁ : ∀ R₁ ∈ normalizedBlowup V (listProdIdeal Js), ∀ J ∈ Js, IsPrincipalAt (pullback V J) R₁ := by
    intro R₁ hR₁
    obtain ⟨R₀, hR₀, hdom⟩ := exists_dominates_of_mem_normalizedBlowup hR₁
    obtain ⟨g, hg⟩ := (hN.var hV hJ₀).2.2.1 R₁ hR₁
    exact isPrincipalAt_pullback_of_listProdIdeal hI hB hV (isLocalSubalgebra_of_mem_normalizedBlowup hB hR₁) ⟨R₀, hR₀, hdom⟩ Js g
      (ne_zero_of_pullback_eq_spanIn hV hJ₀ hR₀ hdom hg) hg
  obtain ⟨V', ⟨m, hm, hmm, rfl⟩, hs, hp⟩ := hT K X π₀ (normalizedBlowup V (listProdIdeal Js)) hG₁
  refine ⟨normalizedBlowup (normalizedBlowup V (listProdIdeal Js)) m,
    hC K X π₀ V _ _ hG ⟨listProdIdeal Js, hJ₀, hJ₀m, rfl⟩ ⟨m, hm, hmm, rfl⟩,
    fun R' hR' => ⟨hs R' hR', fun J hJ => ?_⟩, fun R hR hsR hpR => hp R ?_ hsR⟩
  · obtain ⟨R₁, hR₁, hdom⟩ := exists_dominates_of_mem_normalizedBlowup hR'
    exact isPrincipalAt_pullback_of_dominates hI hV hV₁ hO hR₁ (isLocalSubalgebra_of_mem_normalizedBlowup hB hR') hdom (hpr₁ R₁ hR₁ J hJ)
  · exact (hN.of_princ hV hJ₀ hR).mpr (isPrincipalAt_listProdIdeal Js (fun J hJ => hpR J hJ))

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups

end ToricPrincipalization
