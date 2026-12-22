module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.ToricResolutionHypotheses

@[expose] public section

section GradedTrdegHomogeneousBasis

section DegreeZeroField

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedTranscendenceDegree
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

def degreeZeroField (G : TorusGrading k K j) : IntermediateField k K where
  carrier := G.pc 0
  mul_mem' := fun {x y} hx hy => by simpa using G.mul 0 0 x y hx hy
  one_mem' := G.one
  add_mem' := fun hx hy => (G.pc 0).add_mem hx hy
  zero_mem' := (G.pc 0).zero_mem
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
  inv_mem' := fun x hx => by simpa using G.inv 0 x hx

theorem adjoin_component_zero (G : TorusGrading k K j) : IntermediateField.adjoin k (G.pc 0 : Set K) = degreeZeroField G := by
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr (fun x hx => hx)
  · intro x hx
    exact IntermediateField.subset_adjoin k _ hx

theorem pow_mem_component (G : TorusGrading k K j) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    ∀ n : ℕ, x ^ n ∈ G.pc (n • l)
  | 0 => by simpa using G.one
  | n + 1 => by
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ (pow_mem_component G hx n) hx

theorem zpow_mem_component (G : TorusGrading k K j) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) (n : ℤ) :
    x ^ n ∈ G.pc (n • l) := by
  cases n with
  | ofNat n => simpa using pow_mem_component G hx n
  | negSucc n =>
    rw [zpow_negSucc, negSucc_zsmul]
    exact G.inv _ _ (pow_mem_component G hx (n + 1))

theorem prod_mem_component (G : TorusGrading k K j) {ι : Type*} (s : Finset ι) (f : ι → K)
    (l : ι → (Fin j → ℤ)) (h : ∀ i ∈ s, f i ∈ G.pc (l i)) :
    ∏ i ∈ s, f i ∈ G.pc (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem component_ne_bot_of_mem_span (G : TorusGrading k K j) {l : Fin j → ℤ}
    (hl : l ∈ Submodule.span ℤ {l : Fin j → ℤ | G.pc l ≠ ⊥}) : G.pc l ≠ ⊥ := by
  induction hl using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact (Submodule.ne_bot_iff _).mpr ⟨1, G.one, one_ne_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hx
    obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).mp hy
    exact (Submodule.ne_bot_iff _).mpr ⟨a * b, G.mul _ _ _ _ ha hb, mul_ne_zero ha0 hb0⟩
  | smul n x _ hx =>
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hx
    exact (Submodule.ne_bot_iff _).mpr ⟨a ^ n, zpow_mem_component G ha n, zpow_ne_zero n ha0⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedTranscendenceDegree

end DegreeZeroField

section GradedTrdegHomogeneousBasis

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedTranscendenceDegree
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

abbrev degreeLattice (G : TorusGrading k K j) : Submodule ℤ (Fin j → ℤ) :=
  Submodule.span ℤ {l : Fin j → ℤ | G.pc l ≠ ⊥}

noncomputable def degreeLatticeBasis (G : TorusGrading k K j) : Module.Basis (Fin G.rank) ℤ (degreeLattice G) :=
  Module.finBasis ℤ _

theorem exists_ne_zero_mem_component_degreeLatticeBasis (G : TorusGrading k K j) (i : Fin G.rank) :
    ∃ x ∈ G.pc (degreeLatticeBasis G i : Fin j → ℤ), x ≠ 0 :=
  (Submodule.ne_bot_iff _).mp (component_ne_bot_of_mem_span G (degreeLatticeBasis G i).2)

noncomputable def homogeneousBasisElement (G : TorusGrading k K j) (i : Fin G.rank) : K := Classical.choose (exists_ne_zero_mem_component_degreeLatticeBasis G i)

theorem homogeneousBasisElement_mem (G : TorusGrading k K j) (i : Fin G.rank) : homogeneousBasisElement G i ∈ G.pc (degreeLatticeBasis G i : Fin j → ℤ) :=
  (Classical.choose_spec (exists_ne_zero_mem_component_degreeLatticeBasis G i)).1

theorem homogeneousBasisElement_ne_zero (G : TorusGrading k K j) (i : Fin G.rank) : homogeneousBasisElement G i ≠ 0 :=
  (Classical.choose_spec (exists_ne_zero_mem_component_degreeLatticeBasis G i)).2

theorem prod_zpow_homogeneousBasisElement_mem_component (G : TorusGrading k K j) (c : Fin G.rank → ℤ) :
    ∏ i, homogeneousBasisElement G i ^ c i ∈ G.pc (∑ i, c i • (degreeLatticeBasis G i : Fin j → ℤ)) :=
  prod_mem_component G _ _ _ fun i _ => zpow_mem_component G (homogeneousBasisElement_mem G i) (c i)

theorem prod_zpow_homogeneousBasisElement_ne_zero (G : TorusGrading k K j) (c : Fin G.rank → ℤ) : ∏ i, homogeneousBasisElement G i ^ c i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (homogeneousBasisElement_ne_zero G i)

theorem mem_adjoin_homogeneousBasisElement_of_mem_component (G : TorusGrading k K j) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    x ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousBasisElement G)) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_mem _
  have hl : l ∈ degreeLattice G := Submodule.subset_span ((Submodule.ne_bot_iff _).mpr ⟨x, hx, h0⟩)
  set c := (degreeLatticeBasis G).repr ⟨l, hl⟩
  have hsum : (∑ i, c i • (degreeLatticeBasis G i : Fin j → ℤ)) = l := by
    have := congrArg Subtype.val ((degreeLatticeBasis G).sum_repr ⟨l, hl⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this
  have hy : x * (∏ i, homogeneousBasisElement G i ^ c i)⁻¹ ∈ G.pc 0 := by
    have := G.mul _ _ _ _ hx (G.inv _ _ (prod_zpow_homogeneousBasisElement_mem_component G c))
    rwa [hsum, add_neg_cancel] at this
  have hx' : x = (x * (∏ i, homogeneousBasisElement G i ^ c i)⁻¹) * ∏ i, homogeneousBasisElement G i ^ c i := by
    rw [mul_assoc, inv_mul_cancel₀ (prod_zpow_homogeneousBasisElement_ne_zero G c), mul_one]
  rw [hx']
  refine mul_mem ?_ ?_
  · exact IntermediateField.algebraMap_mem _ (⟨_, hy⟩ : degreeZeroField G)
  · exact _root_.prod_mem fun i _ =>
      _root_.zpow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) _

theorem adjoin_homogeneousBasisElement_eq_top (G : TorusGrading k K j) :
    IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousBasisElement G)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  have key : ∀ y ∈ ⨆ l, G.pc l, y ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousBasisElement G)) :=
    fun y hy => Submodule.iSup_induction _ (motive := fun y =>
      y ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousBasisElement G))) hy
      (fun l y hy => mem_adjoin_homogeneousBasisElement_of_mem_component G hy) (zero_mem _) (fun _ _ => add_mem)
  exact div_mem (key a ha) (key b hb)

theorem isAlgebraic_adjoin_homogeneousBasisElement (G : TorusGrading k K j) :
    Algebra.IsAlgebraic (Algebra.adjoin (degreeZeroField G) (Set.range (homogeneousBasisElement G))) K := by
  refine ⟨fun x => ?_⟩
  have hx : x ∈ IntermediateField.adjoin (degreeZeroField G) (Set.range (homogeneousBasisElement G)) := by
    rw [adjoin_homogeneousBasisElement_eq_top]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun p => AddMonoidAlgebra.coeff p 1) h
    simp at h1
    exact h0 (congrArg Subtype.val h1)
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    show s * (r / s) - r = 0
    field_simp
    ring

noncomputable def monomialDegree (G : TorusGrading k K j) (d : Fin G.rank →₀ ℕ) : Fin j → ℤ :=
  ∑ i, ((d i : ℕ) : ℤ) • (degreeLatticeBasis G i : Fin j → ℤ)

theorem monomialDegree_injective (G : TorusGrading k K j) : Function.Injective (monomialDegree G) := by
  intro d d' h
  have h1 : (∑ i, ((d i : ℕ) : ℤ) • degreeLatticeBasis G i) = ∑ i, ((d' i : ℕ) : ℤ) • degreeLatticeBasis G i := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact h
  have h2 := congrArg (fun x => ⇑((degreeLatticeBasis G).repr x)) h1
  simp only [(degreeLatticeBasis G).repr_sum_self] at h2
  ext i
  exact_mod_cast congrFun h2 i

theorem algebraicIndependent_homogeneousBasisElement (G : TorusGrading k K j) : AlgebraicIndependent (degreeZeroField G) (homogeneousBasisElement G) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  let v : p.support → K := fun d =>
    algebraMap (degreeZeroField G) K (p.coeff d) * ∏ i, homogeneousBasisElement G i ^ (d : Fin G.rank →₀ ℕ) i
  have hv : ∀ d, v d ∈ G.pc (monomialDegree G d.1) := by
    intro d
    have h1 : algebraMap (degreeZeroField G) K (p.coeff d.1) ∈ G.pc 0 := (p.coeff d.1).2
    have h2 : ∏ i, homogeneousBasisElement G i ^ (d : Fin G.rank →₀ ℕ) i ∈ G.pc (monomialDegree G d.1) := by
      have := prod_zpow_homogeneousBasisElement_mem_component G (fun i => ((d : Fin G.rank →₀ ℕ) i : ℤ))
      simpa [monomialDegree] using this
    have h3 := G.mul _ _ _ _ h1 h2
    rw [zero_add] at h3
    exact h3
  have hv0 : ∀ d, v d ≠ 0 := by
    intro d
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (homogeneousBasisElement_ne_zero G i))
    have := MvPolynomial.mem_support_iff.mp d.2
    intro h; apply this
    exact Subtype.ext h
  have hind : iSupIndep (fun d : p.support => G.pc (monomialDegree G d.1)) :=
    G.indep.comp ((monomialDegree_injective G).comp Subtype.val_injective)
  have hli := iSupIndep.linearIndependent _ hind hv hv0
  have hsum : ∑ d : p.support, v d = 0 :=
    (Finset.sum_coe_sort p.support (fun d =>
      algebraMap (degreeZeroField G) K (p.coeff d) * ∏ i, homogeneousBasisElement G i ^ d i)).trans hp
  have := Fintype.linearIndependent_iff.mp hli (fun _ => (1 : k)) (by simpa using hsum)
    ⟨d0, hd0⟩
  exact one_ne_zero this

theorem trdeg_degreeZeroField_eq_rank (G : TorusGrading k K j) : Algebra.trdeg (degreeZeroField G) K = G.rank := by
  have hb : IsTranscendenceBasis (degreeZeroField G) (homogeneousBasisElement G) :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨algebraicIndependent_homogeneousBasisElement G, isAlgebraic_adjoin_homogeneousBasisElement G⟩
  have h := hb.lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h
  exact h.symm

theorem trdeg_eq_effectiveDimension_add_rank (G : TorusGrading k K j) : Algebra.trdeg k K = G.effectiveDimension + G.rank := by
  rw [TorusGrading.effectiveDimension, adjoin_component_zero, ← trdeg_degreeZeroField_eq_rank G]
  exact (trdeg_add_eq (A := K) k (degreeZeroField G)).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedTranscendenceDegree

end GradedTrdegHomogeneousBasis

end GradedTrdegHomogeneousBasis

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

def GradedSurjectionTrdegFormula : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : ℕ)
    (G : TorusGrading k K j) (G' : TorusGrading k K' j) (R : Subalgebra k K) (ρ : R →ₐ[k] K'),
  Function.Surjective ρ → (∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ G.pc l ∧ ρ f = x) →
  G'.effectiveDimension ≤ G.effectiveDimension ∧ Algebra.trdeg k K' = G'.effectiveDimension + G'.rank

variable {k}

theorem trdeg_eq_effectiveDimension_add_rank {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) :
    Algebra.trdeg k K = G.effectiveDimension + G.rank :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedTranscendenceDegree.trdeg_eq_effectiveDimension_add_rank G

theorem GradedTranscendenceDegree.effectiveDimension_le_of_lift {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
    (G : TorusGrading k K j) (G' : TorusGrading k K' j) (R : Subalgebra k K) (ρ : R →ₐ[k] K')
    (hlift : ∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ G.pc l ∧ ρ f = x) : G'.effectiveDimension ≤ G.effectiveDimension := by
  classical
  rw [TorusGrading.effectiveDimension, TorusGrading.effectiveDimension, GradedTranscendenceDegree.adjoin_component_zero, GradedTranscendenceDegree.adjoin_component_zero]
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (GradedTranscendenceDegree.degreeZeroField G')
  have hlift0 : ∀ x : s, ∃ f : R, (f : K) ∈ G.pc 0 ∧ ρ f = ((x : GradedTranscendenceDegree.degreeZeroField G') : K') :=
    fun x => hlift 0 _ (x : GradedTranscendenceDegree.degreeZeroField G').2
  choose f hf0 hf using hlift0
  have i1 : AlgebraicIndependent k (fun x : s => ((x : GradedTranscendenceDegree.degreeZeroField G') : K')) :=
    hs.1.map' (f := (GradedTranscendenceDegree.degreeZeroField G').val) Subtype.val_injective
  have i2 : AlgebraicIndependent k f := by
    apply AlgebraicIndependent.of_comp ρ
    have : (ρ ∘ f) = fun x : s => ((x : GradedTranscendenceDegree.degreeZeroField G') : K') := funext hf
    rw [this]; exact i1
  have i3 : AlgebraicIndependent k (fun x : s => ((f x : R) : K)) :=
    i2.map' (f := R.val) Subtype.val_injective
  let g : s → GradedTranscendenceDegree.degreeZeroField G := fun x => ⟨f x, hf0 x⟩
  have i4 : AlgebraicIndependent k g := AlgebraicIndependent.of_comp (GradedTranscendenceDegree.degreeZeroField G).val i3
  rw [← hs.cardinalMk_eq_trdeg]
  exact i4.cardinalMk_le_trdeg

variable (k)

theorem gradedSurjectionTrdegFormula : GradedSurjectionTrdegFormula k := by
  intro K K' _ _ _ _ j G G' R ρ _ hlift
  exact ⟨GradedTranscendenceDegree.effectiveDimension_le_of_lift G G' R ρ hlift, trdeg_eq_effectiveDimension_add_rank G'⟩

theorem residueGradingTrdeg : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ResidueGradingTrdeg k := by
  intro K K' _ _ _ _ j F G' R ρ _ hs hlift
  exact gradedSurjectionTrdegFormula k K K' j F.G G' R ρ hs hlift

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
