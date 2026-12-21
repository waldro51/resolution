module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ResiduePBasis
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

section ResidueTranscendenceDegree

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {κ : Type u} [Field κ] [Algebra κ K]
  [Algebra κ v.valuationSubring] [IsScalarTower κ v.valuationSubring K]

theorem algebraicIndependentResidues_iff {m : ℕ} (W : Fin m → v.valuationSubring) :
    Desingularization.AlgebraicIndependentResidues κ v (fun i => (W i : K)) ↔
      AlgebraicIndependent κ (fun i => residue v.valuationSubring (W i)) := by
  have e1 : ∀ P : MvPolynomial (Fin m) κ,
      MvPolynomial.aeval (fun i => (W i : K)) P = ((MvPolynomial.aeval W P : v.valuationSubring) : K) := by
    intro P
    exact MvPolynomial.aeval_algebraMap_apply K W P
  have e2 : ∀ P : MvPolynomial (Fin m) κ,
      MvPolynomial.aeval (fun i => residue v.valuationSubring (W i)) P =
        residue v.valuationSubring (MvPolynomial.aeval W P) := by
    intro P
    have := MvPolynomial.aeval_algebraMap_apply (ResidueField v.valuationSubring) W P
    rw [ResidueField.algebraMap_eq] at this
    exact this
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    by_contra hne
    have h1 := h P hne
    rw [e1] at h1
    rw [e2, residue_eq_zero_iff] at hP
    exact (lt_irrefl _ (h1 ▸ hP))
  · intro h P hne
    rw [e1]
    refine le_antisymm (MvPolynomial.aeval W P).2 (not_lt.1 fun hlt => hne (h P ?_))
    rw [e2, residue_eq_zero_iff]
    exact hlt

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {κ : Type u} [Field κ] [Algebra κ K]
  [Algebra κ v.valuationSubring] [IsScalarTower κ v.valuationSubring K]

theorem isAlgebraic_residueField_of_maximal {m : ℕ} (W : Fin m → v.valuationSubring)
    (hW : AlgebraicIndependent κ (fun i => residue v.valuationSubring (W i)))
    (hmax : ∀ W' : Fin (m + 1) → v.valuationSubring,
      ¬ AlgebraicIndependent κ (fun i => residue v.valuationSubring (W' i))) :
    Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range fun i => residue v.valuationSubring (W i)))
      (ResidueField v.valuationSubring) := by
  constructor
  intro y
  by_contra hy
  obtain ⟨g, rfl⟩ := residue_surjective (R := v.valuationSubring) y
  have h1 : AlgebraicIndependent κ (fun o : Option (Fin m) =>
      Option.elim o (residue v.valuationSubring g) (fun i => residue v.valuationSubring (W i))) :=
    (AlgebraicIndependent.option_iff_transcendental hW _).2 hy
  apply hmax (Fin.cons g W)
  have := h1.comp (finSuccEquiv m) (finSuccEquiv m).injective
  convert this using 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem trdeg_eq_of_maximal_algebraicIndependent {m : ℕ} (W : Fin m → v.valuationSubring)
    (hW : AlgebraicIndependent κ (fun i => residue v.valuationSubring (W i)))
    (hmax : ∀ W' : Fin (m + 1) → v.valuationSubring,
      ¬ AlgebraicIndependent κ (fun i => residue v.valuationSubring (W' i)))
    (k1 : IntermediateField κ (ResidueField v.valuationSubring))
    (hk1 : ∀ i, residue v.valuationSubring (W i) ∈ k1) :
    Algebra.trdeg κ k1 = m := by
  have := isAlgebraic_residueField_of_maximal v W hW hmax
  apply le_antisymm
  · calc Algebra.trdeg κ k1 ≤ Algebra.trdeg κ (ResidueField v.valuationSubring) :=
          trdeg_le_of_injective k1.val Subtype.val_injective
      _ ≤ Cardinal.mk (Set.range fun i => residue v.valuationSubring (W i)) :=
          Algebra.IsAlgebraic.trdeg_le_cardinalMk κ _
      _ ≤ m := by
          have := Cardinal.mk_range_le_lift (f := fun i => residue v.valuationSubring (W i))
          simpa using this
  · have h2 : AlgebraicIndependent κ (fun i => (⟨residue v.valuationSubring (W i), hk1 i⟩ : k1)) :=
      AlgebraicIndependent.of_comp k1.val hW
    have := h2.lift_cardinalMk_le_trdeg
    simpa using this

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

end ResidueTranscendenceDegree

section CenterResidueField

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)

def unitBallSubring : Subring Ω where
  carrier := {x | x ∈ L ∧ w x ≤ 1}
  mul_mem' := fun ha hb => ⟨L.mul_mem ha.1 hb.1, by rw [map_mul]; exact mul_le_one' ha.2 hb.2⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' := fun ha hb => ⟨L.add_mem ha.1 hb.1, le_trans (w.map_add _ _) (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' := fun ha => ⟨L.neg_mem ha.1, by rw [Valuation.map_neg]; exact ha.2⟩

def unitBallToValuationSubring : unitBallSubring w L →+* (Desingularization.restrict w L).valuationSubring where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def unitBallResidue : unitBallSubring w L →+* ResidueField (Desingularization.restrict w L).valuationSubring :=
  (residue _).comp (unitBallToValuationSubring w L)

theorem unitBallResidue_eq_zero_iff (x : unitBallSubring w L) : unitBallResidue w L x = 0 ↔ w (x : Ω) < 1 := by
  show residue _ (unitBallToValuationSubring w L x) = 0 ↔ _
  rw [residue_eq_zero_iff]
  rfl

theorem mem_unitBallSubring_of_mem_centerLocalization (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1) :
    ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w D, x ∈ unitBallSubring w L := by
  rintro _ ⟨g, hg, h, hh, hw, rfl⟩
  refine ⟨L.div_mem (hD g hg).1 (hD h hh).1, ?_⟩
  rw [map_div₀, hw, div_one]
  exact (hD g hg).2

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω}

def centerLocalizationSubring (D : Subalgebra κ Ω) : Subring Ω where
  carrier := Desingularization.LogResolution.LocalMonomialization.centerLocalization w D
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, hw, rfl⟩ ⟨g', hg', h', hh', hw', rfl⟩
    exact ⟨g * g', D.mul_mem hg hg', h * h', D.mul_mem hh hh', by rw [map_mul, hw, hw', one_mul],
      by rw [div_mul_div_comm]⟩
  one_mem' := ⟨1, D.one_mem, 1, D.one_mem, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, hw, rfl⟩ ⟨g', hg', h', hh', hw', rfl⟩
    have h0 : h ≠ 0 := fun h0 => by simp [h0] at hw
    have h0' : h' ≠ 0 := fun h0 => by simp [h0] at hw'
    exact ⟨g * h' + h * g', D.add_mem (D.mul_mem hg hh') (D.mul_mem hh hg'), h * h', D.mul_mem hh hh',
      by rw [map_mul, hw, hw', one_mul], by rw [div_add_div _ _ h0 h0']⟩
  zero_mem' := ⟨0, D.zero_mem, 1, D.one_mem, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨g, hg, h, hh, hw, rfl⟩
    exact ⟨-g, D.neg_mem hg, h, hh, hw, by rw [neg_div]⟩

theorem mem_centerSubring_of_mem (D : Subalgebra κ Ω) {x : Ω} (hx : x ∈ D) : x ∈ centerLocalizationSubring w D :=
  ⟨x, hx, 1, D.one_mem, by simp, by simp⟩

variable (L : IntermediateField κ Ω) (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1)

def centerLocalizationToUnitBall : centerLocalizationSubring w D →+* unitBallSubring w L where
  toFun x := ⟨x.1, mem_unitBallSubring_of_mem_centerLocalization w L D hD x.1 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def centerLocalizationToResidueField : centerLocalizationSubring w D →+* ResidueField (Desingularization.restrict w L).valuationSubring :=
  (unitBallResidue w L).comp (centerLocalizationToUnitBall w L D hD)

theorem centerResidueMap_eq_zero_iff (x : centerLocalizationSubring w D) : centerLocalizationToResidueField w L D hD x = 0 ↔ w (x : Ω) < 1 :=
  unitBallResidue_eq_zero_iff w L _

include hD in
theorem valuation_le_one_of_mem_centerSubring (x : centerLocalizationSubring w D) : w (x : Ω) ≤ 1 := (mem_unitBallSubring_of_mem_centerLocalization w L D hD x.1 x.2).2

theorem centerResidueMap_ne_zero_iff (x : centerLocalizationSubring w D) : centerLocalizationToResidueField w L D hD x ≠ 0 ↔ w (x : Ω) = 1 := by
  rw [ne_eq, centerResidueMap_eq_zero_iff]
  constructor
  · intro h
    exact le_antisymm (valuation_le_one_of_mem_centerSubring w L D hD x) (not_lt.1 h)
  · intro h
    rw [h]
    exact lt_irrefl _

theorem coe_sum_pMonomial_mul_pow_centerSubring {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) (U : ι → centerLocalizationSubring w D)
    (A : (ι → Fin p) → centerLocalizationSubring w D) :
    ((∑ I, pMonomial p U I * A I ^ p : centerLocalizationSubring w D) : Ω) = ∑ I, pMonomial p (fun i => (U i : Ω)) I * (A I : Ω) ^ p := by
  have := map_sum (centerLocalizationSubring w D).subtype (fun I => pMonomial p U I * A I ^ p) Finset.univ
  simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial] at this
  exact this

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)
  [Algebra κ (Desingularization.restrict w L).valuationSubring] [IsScalarTower κ (Desingularization.restrict w L).valuationSubring L]
  (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1)

theorem centerResidueMap_algebraMap (c : κ) :
    centerLocalizationToResidueField w L D hD ⟨algebraMap κ Ω c, mem_centerSubring_of_mem w D (D.algebraMap_mem c)⟩ =
      algebraMap κ (ResidueField (Desingularization.restrict w L).valuationSubring) c := by
  rw [IsScalarTower.algebraMap_apply κ (Desingularization.restrict w L).valuationSubring
    (ResidueField (Desingularization.restrict w L).valuationSubring) c, ResidueField.algebraMap_eq]
  show residue _ (unitBallToValuationSubring w L _) = _
  congr 1
  apply Subtype.ext
  rw [show ((algebraMap κ (Desingularization.restrict w L).valuationSubring c : (Desingularization.restrict w L).valuationSubring) : L) =
    algebraMap κ L c by rw [IsScalarTower.algebraMap_apply κ (Desingularization.restrict w L).valuationSubring L c]; rfl]
  rfl

noncomputable def centerLocalizationResidueSubfield : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring) :=
  { (centerLocalizationToResidueField w L D hD).range with
    algebraMap_mem' := fun c => ⟨_, centerResidueMap_algebraMap w L D hD c⟩
    inv_mem' := by
      rintro _ ⟨x, rfl⟩
      by_cases h0 : centerLocalizationToResidueField w L D hD x = 0
      · rw [h0, inv_zero]; exact ⟨0, map_zero _⟩
      · have hx1 : w (x : Ω) = 1 := (centerResidueMap_ne_zero_iff w L D hD x).1 h0
        obtain ⟨g, hg, h, hh, hw, hxe⟩ := x.2
        have hg1 : w g = 1 := by
          have := hx1; rw [hxe, map_div₀, hw, div_one] at this; exact this
        have hmem : (x : Ω)⁻¹ ∈ centerLocalizationSubring w D := ⟨h, hh, g, hg, hg1, by rw [hxe, inv_div]⟩
        refine ⟨⟨_, hmem⟩, ?_⟩
        have hx0 : (x : Ω) ≠ 0 := by intro h0'; rw [h0', map_zero] at hx1; exact zero_ne_one hx1
        have hmul : (⟨_, hmem⟩ : centerLocalizationSubring w D) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
        have := congrArg (centerLocalizationToResidueField w L D hD) hmul
        rw [map_mul, map_one] at this
        exact eq_inv_of_mul_eq_one_left this }

theorem adjoin_le_centerResidueField (S : Set (ResidueField (Desingularization.restrict w L).valuationSubring))
    (hS : S ⊆ Set.range (centerLocalizationToResidueField w L D hD)) : IntermediateField.adjoin κ S ≤ centerLocalizationResidueSubfield w L D hD :=
  IntermediateField.adjoin_le_iff.2 hS

theorem centerResidueMap_mem_of_generators (k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring)) (G : Set Ω)
    (hDG : D = Algebra.adjoin κ G)
    (hG : ∀ g (hg : g ∈ G), centerLocalizationToResidueField w L D hD ⟨g, mem_centerSubring_of_mem w D (hDG ▸ Algebra.subset_adjoin hg)⟩ ∈ k1) :
    ∀ x : centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x ∈ k1 := by
  have hDk : ∀ d (hd : d ∈ Algebra.adjoin κ G), centerLocalizationToResidueField w L D hD ⟨d, mem_centerSubring_of_mem w D (hDG ▸ hd)⟩ ∈ k1 := by
    intro d hd
    induction hd using Algebra.adjoin_induction with
    | mem g hg => exact hG g hg
    | algebraMap c =>
      have := centerResidueMap_algebraMap w L D hD c
      rw [this]
      exact k1.algebraMap_mem c
    | add a b ha hb iha ihb =>
      have e : (⟨a + b, mem_centerSubring_of_mem w D (hDG ▸ Subalgebra.add_mem _ ha hb)⟩ : centerLocalizationSubring w D) =
        ⟨a, mem_centerSubring_of_mem w D (hDG ▸ ha)⟩ + ⟨b, mem_centerSubring_of_mem w D (hDG ▸ hb)⟩ := rfl
      rw [e, map_add]
      exact add_mem iha ihb
    | mul a b ha hb iha ihb =>
      have e : (⟨a * b, mem_centerSubring_of_mem w D (hDG ▸ Subalgebra.mul_mem _ ha hb)⟩ : centerLocalizationSubring w D) =
        ⟨a, mem_centerSubring_of_mem w D (hDG ▸ ha)⟩ * ⟨b, mem_centerSubring_of_mem w D (hDG ▸ hb)⟩ := rfl
      rw [e, map_mul]
      exact mul_mem iha ihb
  intro x
  obtain ⟨g, hg, h, hh, hw, hxe⟩ := x.2
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hw; exact zero_ne_one hw
  have hg' := hDk g (hDG ▸ hg)
  have hh' := hDk h (hDG ▸ hh)
  have hpsih : centerLocalizationToResidueField w L D hD ⟨h, mem_centerSubring_of_mem w D hh⟩ ≠ 0 := (centerResidueMap_ne_zero_iff w L D hD _).2 hw
  have hmul : x * ⟨h, mem_centerSubring_of_mem w D hh⟩ = ⟨g, mem_centerSubring_of_mem w D hg⟩ :=
    Subtype.ext (by show (x : Ω) * h = g; rw [hxe, div_mul_cancel₀ _ hh0])
  have := congrArg (centerLocalizationToResidueField w L D hD) hmul
  rw [map_mul] at this
  rw [← eq_div_iff hpsih] at this
  rw [this]
  exact div_mem hg' hh'

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

end CenterResidueField

section CenterSubringResiduePBasis

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

section
variable (p : ℕ) [hp : Fact p.Prime]
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)
  [Algebra κ (Desingularization.restrict w L).valuationSubring] [IsScalarTower κ (Desingularization.restrict w L).valuationSubring L]
  (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1)

theorem coe_sum_pMonomial_mul_pow_intermediateField {ι : Type} [Fintype ι] [DecidableEq ι]
    (k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring)) (u : ι → k1)
    (c : (ι → Fin p) → k1) :
    ((∑ I, pMonomial p u I * c I ^ p : k1) : ResidueField (Desingularization.restrict w L).valuationSubring) =
      ∑ I, pMonomial p (fun i => (u i : ResidueField (Desingularization.restrict w L).valuationSubring)) I *
        (c I : ResidueField (Desingularization.restrict w L).valuationSubring) ^ p := by
  have := map_sum k1.val.toRingHom (fun I => pMonomial p u I * c I ^ p) Finset.univ
  simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial] at this
  exact this

theorem centerSubring_residuePBasis_of_isPBasis {ι : Type} [Fintype ι] [DecidableEq ι]
    (k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring))
    (hin : ∀ x : centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x ∈ k1)
    (hon : ∀ y ∈ k1, ∃ x : centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x = y)
    (u : ι → centerLocalizationSubring w D) (hpb : IsPBasis p (fun i => (⟨centerLocalizationToResidueField w L D hD (u i), hin _⟩ : k1))) :
    (∀ i, ((u i : centerLocalizationSubring w D) : Ω) ∈ centerLocalizationSubring w D ∧ w (u i : Ω) = 1) ∧
    (∀ g ∈ centerLocalizationSubring w D, ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ centerLocalizationSubring w D) ∧
      w (g - ∑ I, (∏ i, (u i : Ω) ^ (I i : ℕ)) * a I ^ p) < 1) ∧
    ∀ a : (ι → Fin p) → Ω, (∀ I, a I ∈ centerLocalizationSubring w D) →
      w (∑ I, (∏ i, (u i : Ω) ^ (I i : ℕ)) * a I ^ p) < 1 → ∀ I, w (a I) < 1 := by
  have hind := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPIndependent_of_isPBasis p hpb
  refine ⟨fun i => ⟨(u i).2, ?_⟩, ?_, ?_⟩
  · refine (centerResidueMap_ne_zero_iff w L D hD (u i)).1 fun h0 => ne_zero_of_isPIndependent p hind i ?_
    exact Subtype.ext h0
  · intro g hg
    obtain ⟨c, hc, -⟩ := hpb ⟨centerLocalizationToResidueField w L D hD ⟨g, hg⟩, hin _⟩
    choose A hA using fun I => hon (c I : ResidueField (Desingularization.restrict w L).valuationSubring) (c I).2
    refine ⟨fun I => (A I : Ω), fun I => (A I).2, ?_⟩
    have h0 : centerLocalizationToResidueField w L D hD (⟨g, hg⟩ - ∑ I, pMonomial p u I * A I ^ p) = 0 := by
      have hc' := congrArg (fun y : k1 => (y : ResidueField (Desingularization.restrict w L).valuationSubring)) hc
      simp only at hc'
      rw [coe_sum_pMonomial_mul_pow_intermediateField] at hc'
      rw [map_sub, map_sum]
      simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial, hA]
      rw [hc']
      exact sub_self _
    rw [centerResidueMap_eq_zero_iff] at h0
    have e : ((⟨g, hg⟩ - ∑ I, pMonomial p u I * A I ^ p : centerLocalizationSubring w D) : Ω) =
        g - ∑ I, (∏ i, (u i : Ω) ^ (I i : ℕ)) * (A I : Ω) ^ p := by
      rw [show ((⟨g, hg⟩ - ∑ I, pMonomial p u I * A I ^ p : centerLocalizationSubring w D) : Ω) =
        g - ((∑ I, pMonomial p u I * A I ^ p : centerLocalizationSubring w D) : Ω) from rfl, coe_sum_pMonomial_mul_pow_centerSubring]; rfl
    rwa [e] at h0
  · intro a ha hs I
    let A : (ι → Fin p) → centerLocalizationSubring w D := fun I => ⟨a I, ha I⟩
    have h0 : centerLocalizationToResidueField w L D hD (∑ I, pMonomial p u I * A I ^ p) = 0 := by
      rw [centerResidueMap_eq_zero_iff, coe_sum_pMonomial_mul_pow_centerSubring]; exact hs
    rw [map_sum] at h0
    simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial] at h0
    have h1 : (∑ I, pMonomial p (fun i => (⟨centerLocalizationToResidueField w L D hD (u i), hin _⟩ : k1)) I *
        (⟨centerLocalizationToResidueField w L D hD (A I), hin _⟩ : k1) ^ p) = 0 := by
      apply Subtype.ext
      rw [coe_sum_pMonomial_mul_pow_intermediateField]
      exact h0
    have h2 := hind _ h1 I
    have h3 : centerLocalizationToResidueField w L D hD (A I) = 0 := congrArg Subtype.val h2
    exact (centerResidueMap_eq_zero_iff w L D hD (A I)).1 h3

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)
  [Algebra κ (Desingularization.restrict w L).valuationSubring] [IsScalarTower κ (Desingularization.restrict w L).valuationSubring L]
  (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1)

theorem exists_mvPolynomial_valuation_lt_one_of_isAlgebraic (k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring))
    (hon : ∀ y ∈ k1, ∃ x : centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x = y)
    (halg : ∀ y : ResidueField (Desingularization.restrict w L).valuationSubring, IsAlgebraic k1 y) (W : Fin 0 → L) :
    ∀ g ∈ (L : Set Ω), w g ≤ 1 → ∃ P : MvPolynomial (Option (Fin 0)) Ω, (∀ m, P.coeff m ∈ centerLocalizationSubring w D) ∧
      (∃ m, w (P.coeff m) = 1) ∧
      w (MvPolynomial.eval (fun o => Option.elim o g (fun i => (W i : Ω))) P) < 1 := by
  classical
  intro g hgL hg1
  let G : unitBallSubring w L := ⟨g, hgL, hg1⟩
  obtain ⟨q, hq0, hq⟩ := halg (unitBallResidue w L G)
  choose A hA using fun i => hon ((q.coeff i : k1) : ResidueField (Desingularization.restrict w L).valuationSubring)
    (q.coeff i).2
  let n := q.natDegree
  let P : MvPolynomial (Option (Fin 0)) Ω :=
    ∑ i ∈ Finset.range (n + 1), MvPolynomial.monomial (Finsupp.single none i) ((A i : Ω))
  have hcoeff : ∀ m, P.coeff m =
      ∑ i ∈ Finset.range (n + 1), if Finsupp.single none i = m then (A i : Ω) else 0 := by
    intro m
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine ⟨P, fun m => ?_, ⟨Finsupp.single none n, ?_⟩, ?_⟩
  · rw [hcoeff]
    exact Subring.sum_mem _ fun i _ => by
      split_ifs
      · exact (A i).2
      · exact Subring.zero_mem _
  · rw [hcoeff, Finset.sum_eq_single n]
    · rw [if_pos rfl]
      refine (centerResidueMap_ne_zero_iff w L D hD (A n)).1 ?_
      rw [hA]
      intro h0
      apply hq0
      have : q.leadingCoeff = 0 := Subtype.ext h0
      exact Polynomial.leadingCoeff_eq_zero.1 this
    · intro i _ hi
      rw [if_neg]
      intro h; apply hi
      have := congrArg (fun f => f none) h
      simpa using this
    · intro h; exact absurd (Finset.self_mem_range_succ n) h
  · have he : MvPolynomial.eval (fun o => Option.elim o g (fun i => (W i : Ω))) P =
        ∑ i ∈ Finset.range (n + 1), (A i : Ω) * g ^ i := by
      simp [P, MvPolynomial.eval_monomial, Finsupp.prod_single_index]
    rw [he]
    let S : unitBallSubring w L := ∑ i ∈ Finset.range (n + 1), centerLocalizationToUnitBall w L D hD (A i) * G ^ i
    have hS : (S : Ω) = ∑ i ∈ Finset.range (n + 1), (A i : Ω) * g ^ i := by
      have := map_sum (unitBallSubring w L).subtype (fun i => centerLocalizationToUnitBall w L D hD (A i) * G ^ i) (Finset.range (n + 1))
      simp only [map_mul, map_pow] at this
      exact this
    rw [← hS, ← unitBallResidue_eq_zero_iff]
    have : unitBallResidue w L S = Polynomial.aeval (unitBallResidue w L G) q := by
      rw [Polynomial.aeval_eq_sum_range]
      simp only [S, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      congr 1
      show centerLocalizationToResidueField w L D hD (A i) = _
      rw [hA]
      rfl
    rw [this, hq]

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

end CenterSubringResiduePBasis
