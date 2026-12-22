module

public import Desingularization.LogResolution.UniformizationStates.RadicalApproximation
public import Desingularization.HahnEmbedding.MovingCoefficients
public import Desingularization.HahnEmbedding.LeadingTermGraph
public import Mathlib.FieldTheory.AlgebraicClosure
public import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugates
public import Desingularization.LogResolution.AbhyankarInequality.HenselizationBasicProperties

@[expose] public section

section AlgebraicClosureApproximation

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace FrobeniusPowerImage

lemma norm_eq_of_norm_sub_lt {P : Type u} [NormedField P] [IsUltrametricDist P] {a b : P}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 := IsUltrametricDist.norm_add_le_max (a - b) b
  have h2 := IsUltrametricDist.norm_add_le_max (b - a) a
  rw [sub_add_cancel] at h1
  rw [sub_add_cancel, norm_sub_rev] at h2
  apply le_antisymm
  · exact h1.trans (max_le h.le le_rfl)
  · rcases le_max_iff.1 h2 with h3 | h3
    · linarith
    · exact h3

theorem exists_mem_algebraicClosure_norm_sub_le {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (M : IntermediateField k P) (τ : P) (r s : ℝ) (hrs : r < s)
    (hyp : ∀ h : P ≃ₐ[k] P, IsIsometryFixing (M : Set P) h → ‖h τ - τ‖ ≤ r) :
    ∃ c ∈ algebraicClosure M P, ‖τ - c‖ ≤ s := by
  haveI := hBig.ac
  have hr0 : 0 ≤ r := by
    have := hyp AlgEquiv.refl ⟨fun _ => rfl, fun _ _ => rfl⟩
    simpa using this
  by_contra H
  push_neg at H
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  obtain ⟨b, hb⟩ := hBig.onto t (hr0.trans hrt.le)
  let C := algebraicClosure M P
  haveI : IsAlgClosed C := IsAlgClosure.isAlgClosed M
  let φ : C →+* P := algebraMap C P
  obtain ⟨L, σ, hσ, ⟨hτL, hστ⟩, hfix⟩ := Desingularization.AbsorbingWords.HahnSeriesApproximation.exists_subfield_ringHom_close φ (b := τ) (b' := τ + b)
    (fun c => by
      rw [add_sub_cancel_left, hb]
      exact lt_trans hts (H c c.2))
  obtain ⟨ρ, hρ, hρσ⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv P hBig.sph L σ hσ
  have hρC : ∀ c : C, ρ (c : P) = c := by
    intro c
    obtain ⟨hc, hc'⟩ := hfix c
    exact (hρσ ⟨φ c, hc⟩).trans hc'
  have hρM : ∀ x ∈ M, ρ x = x := by
    intro x hx
    have : x ∈ C := by
      have := (algebraicClosure M P).algebraMap_mem (⟨x, hx⟩ : M)
      simpa using this
    exact hρC ⟨x, this⟩
  let h : P ≃ₐ[k] P := AlgEquiv.ofRingEquiv (f := ρ) (fun x => hρM _ (M.algebraMap_mem x))
  have hiso : IsIsometryFixing (M : Set P) h := by
    refine ⟨fun x => ?_, fun x hx => hρM x hx⟩
    by_cases hx : x = 0
    · simp [h, hx]
    · exact norm_eq_of_norm_sub_lt (hρ x hx)
  have h1 := hyp h hiso
  have h2 : h τ = τ + b := by
    have := hρσ ⟨τ, hτL⟩
    simp only [h, AlgEquiv.ofRingEquiv_apply]
    rw [this, hστ]
  rw [h2, add_sub_cancel_left, hb] at h1
  linarith

end FrobeniusPowerImage
end Desingularization.LogResolution.AlgClosedValuedFields

end AlgebraicClosureApproximation

section SphericallyCompleteAlgClosed

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace FrobeniusPowerImage

structure IsAlgClosedSphericallyComplete (P : Type u) [NormedField P] : Prop where
  ac : IsAlgClosed P
  sph : Desingularization.AbsorbingWords.SphericallyComplete P
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r

def IsometricEmbeddingExtends : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P], IsAlgClosedSphericallyComplete P → ∀ (M : Subfield P) (σ : M →+* P),
    (∀ x, ‖σ x‖ = ‖(x : P)‖) →
    ((Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.mk M < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∨
      Set.range σ = (M : Set P)) →
    ∃ g : P ≃+* P, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ x : M, g x = σ x

variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma valuation_eq_norm (x : P) : ((NormedField.valuation (K := P) x : ℝ≥0) : ℝ) = ‖x‖ := rfl

theorem exists_isIsometryFixing_apply_eq_of_minpoly (hU : IsometricEmbeddingExtends.{u}) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (E : IntermediateField k P)
    (hG : LocalMonomialization.HasIsometricConjugates (NormedField.valuation (K := P)) E) (c c' : P) (hc : IsIntegral E c)
    (hc' : aeval c' (minpoly E c) = 0) :
    ∃ h : P ≃ₐ[k] P, IsIsometryFixing (E : Set P) h ∧ h c = c' := by
  haveI := hBig.ac
  let C := algebraicClosure E P
  haveI : IsAlgClosed C := IsAlgClosure.isAlgClosed E
  have hcC : c ∈ C := mem_algebraicClosure_iff.2 hc.isAlgebraic
  have hc'C : c' ∈ C := mem_algebraicClosure_iff.2 ⟨minpoly E c, minpoly.ne_zero hc, hc'⟩
  let x : C := ⟨c, hcC⟩
  let y : C := ⟨c', hc'C⟩
  have hmx : minpoly E x = minpoly E c := (IntermediateField.minpoly_eq x).symm ▸ rfl
  have hy : aeval y (minpoly E x) = 0 := by
    apply (algebraMap C P).injective
    rw [map_zero, hmx, ← aeval_algebraMap_apply]
    exact hc'
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := E) (E := C) (K := C)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) hy
  have hbij : Function.Bijective φ := by
    haveI : Module.IsTorsionFree E C := by
      set_option synthInstance.maxHeartbeats 400000 in infer_instance
    exact Algebra.IsAlgebraic.algHom_bijective φ
  have hφiso : ∀ z : C, ‖((φ z : C) : P)‖ = ‖(z : P)‖ := by
    intro z
    have hzI : IsIntegral E (z : P) := (mem_algebraicClosure_iff.1 z.2).isIntegral
    have hroot : aeval ((φ z : C) : P) (minpoly E (z : P)) = 0 := by
      rw [← IntermediateField.minpoly_eq z]
      show aeval (algebraMap C P (φ z)) _ = 0
      rw [aeval_algebraMap_apply, aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
    have := hG (z : P) ((φ z : C) : P) hzI hroot
    have h2 := congrArg (fun t : ℝ≥0 => (t : ℝ)) this
    simpa [valuation_eq_norm] using h2
  have hφE : ∀ e (he : e ∈ E), ((φ (algebraMap E C ⟨e, he⟩) : C) : P) = e := by
    intro e he; rw [φ.commutes]; rfl
  let σ : C.toSubfield →+* P := (algebraMap C P).comp (φ : C →+* C)
  have hσiso : ∀ z : C.toSubfield, ‖σ z‖ = ‖(z : P)‖ := fun z => hφiso z
  have hσrange : Set.range σ = (C.toSubfield : Set P) := by
    ext t; constructor
    · rintro ⟨z, rfl⟩; exact (φ z).2
    · intro ht
      obtain ⟨z, hz⟩ := hbij.2 (⟨t, ht⟩ : C)
      exact ⟨z, by simp [σ, hz]⟩
  obtain ⟨g, hgiso, hgσ⟩ := hU P ⟨hBig.ac, hBig.sph, hBig.onto⟩ C.toSubfield σ hσiso
    (Or.inr hσrange)
  have hgE : ∀ e ∈ E, g e = e := by
    intro e he
    have hmem : e ∈ C.toSubfield := (algebraicClosure E P).algebraMap_mem (⟨e, he⟩ : E)
    have := hgσ ⟨e, hmem⟩
    rw [this]
    exact hφE e he
  let h : P ≃ₐ[k] P := AlgEquiv.ofRingEquiv (f := g) (fun r => hgE _ (E.algebraMap_mem r))
  refine ⟨h, ⟨fun t => hgiso t, fun t ht => hgE t ht⟩, ?_⟩
  show g c = c'
  rw [hgσ ⟨c, hcC⟩]
  show ((φ x : C) : P) = c'
  rw [hφ]

end FrobeniusPowerImage
end Desingularization.LogResolution.AlgClosedValuedFields

end SphericallyCompleteAlgClosed

section PerfectClosureApproximation

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace FrobeniusPowerImage

variable {k : Type u} [Field k] {P : Type u} [NormedField P] [Algebra k P]

lemma add_pow_char_pow {p : ℕ} [Fact p.Prime] [CharP P p] (x y : P) (n : ℕ) :
    (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n := by
  have := map_add (iterateFrobenius P p n) x y
  simpa [iterateFrobenius_def] using this

lemma sub_pow_char_pow {p : ℕ} [Fact p.Prime] [CharP P p] (x y : P) (n : ℕ) :
    (x - y) ^ p ^ n = x ^ p ^ n - y ^ p ^ n := by
  have := map_sub (iterateFrobenius P p n) x y
  simpa [iterateFrobenius_def] using this

lemma pow_char_pow_add_mem (M : IntermediateField k P) {p : ℕ} {x : P} {e : ℕ} (h : x ^ p ^ e ∈ M) (f : ℕ) :
    x ^ p ^ (e + f) ∈ M := by
  rw [pow_add, pow_mul]; exact pow_mem h _

def perfectClosure (M : IntermediateField k P) (p : ℕ) [Fact p.Prime] [CharP P p] : IntermediateField k P where
  carrier := {x | ∃ e : ℕ, x ^ p ^ e ∈ M}
  mul_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [mul_pow]
    exact M.mul_mem (pow_char_pow_add_mem M he f) (by rw [Nat.add_comm]; exact pow_char_pow_add_mem M hf e)
  one_mem' := ⟨0, by simpa using M.one_mem⟩
  add_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [add_pow_char_pow]
    exact M.add_mem (pow_char_pow_add_mem M he f) (by rw [Nat.add_comm]; exact pow_char_pow_add_mem M hf e)
  zero_mem' := ⟨0, by simpa using M.zero_mem⟩
  algebraMap_mem' r := ⟨0, by simpa using M.algebraMap_mem r⟩
  inv_mem' := by
    rintro x ⟨e, he⟩
    exact ⟨e, by rw [inv_pow]; exact M.inv_mem he⟩

end FrobeniusPowerImage

open Desingularization.LogResolution.AlgClosedValuedFields.FrobeniusPowerImage in
theorem almostInvariantNearPerfectClosure_of_powerApproximationOfStableDiscs {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA1 : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      Henselization.IsTrivialOn k Ω w → LocalMonomialization.PowerApproximationOfStableDiscs k Ω w p)
    (hU : IsometricEmbeddingExtends.{u}) : AlmostInvariantNearPerfectClosure k p := by
  intro P _ _ _ hBig M τ r r' hrr hyp
  haveI := hBig.ac
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  let w := NormedField.valuation (K := P)
  have hw : Henselization.IsTrivialOn k P w := fun c hc =>
    NNReal.eq (by rw [valuation_eq_norm, NNReal.coe_one]; exact hBig.triv c hc)
  obtain ⟨s, hrs, hsr'⟩ := exists_between hrr
  obtain ⟨s', hss', hs'r'⟩ := exists_between hsr'
  obtain ⟨c, hcC, hTc⟩ := exists_mem_algebraicClosure_norm_sub_le hBig M τ r s hrs hyp
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hTc
  let E₀ := Desingularization.LogResolution.AlgClosedValuedFields.FrobeniusPowerImage.perfectClosure M p
  let E := Henselization.HenselizationField.henselizationField w E₀
  have hG : LocalMonomialization.HasIsometricConjugates w E := Henselization.henselizationHasIsometricConjugates_of_isTrivialOn (p := p) hw (Henselization.henselizationBasicProperties_of_isTrivialOn hw) E₀ E rfl
  have hME : M ≤ E := fun x hx =>
    Henselization.HenselizationField.self_subset_henselization w E₀ (show x ∈ E₀ from ⟨0, by simpa using hx⟩)
  have hcI : IsIntegral E c := by
    obtain ⟨f, hfm, hf⟩ := (mem_algebraicClosure_iff.1 hcC).isIntegral
    refine ⟨f.map (IntermediateField.inclusion hME : M →+* E), hfm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hf
  by_cases key : ∀ τ', aeval τ' (minpoly E c) = 0 → w (τ - τ') < LocalMonomialization.valDist w τ E
  · exfalso
    obtain ⟨j, hj, -, a, haE, ha⟩ := hA1 P w hw E τ c hG hcI key
    have hdpos : 0 < LocalMonomialization.valDist w τ E ^ p ^ j := lt_of_le_of_lt zero_le ha
    obtain ⟨a', ha'E₀, haa'⟩ := ((Henselization.HenselizationField.mem_henselization_iff w E₀).1 haE).2 _ hdpos
    have h1 : w (τ ^ p ^ j - a') < LocalMonomialization.valDist w τ E ^ p ^ j := by
      have := w.map_add (τ ^ p ^ j - a) (a - a')
      rw [sub_add_sub_cancel] at this
      exact lt_of_le_of_lt this (max_lt ha haa')
    obtain ⟨e, he⟩ := ha'E₀
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a' (pow_pos (Fact.out : p.Prime).pos j)
    have hbE : b ∈ E := Henselization.HenselizationField.self_subset_henselization w E₀
      (show b ∈ E₀ from ⟨j + e, by rw [pow_add, pow_mul, hb]; exact he⟩)
    have h2 : w (τ - b) ^ p ^ j = w (τ ^ p ^ j - a') := by rw [← map_pow, Desingularization.LogResolution.AlgClosedValuedFields.FrobeniusPowerImage.sub_pow_char_pow, hb]
    have h3 : LocalMonomialization.valDist w τ E ≤ w (τ - b) := Henselization.HenselizationField.valDist_le_valuation_sub w τ E hbE
    have h4 := pow_le_pow_left₀ zero_le h3 (p ^ j)
    rw [h2] at h4
    exact absurd h1 (not_lt.2 h4)
  · push_neg at key
    obtain ⟨c', hc', hdc'⟩ := key
    obtain ⟨h, hh, hhc⟩ := exists_isIsometryFixing_apply_eq_of_minpoly hU hBig E hG c c' hcI hc'
    have h1 := hyp h ⟨hh.1, fun x hx => hh.2 x (hME hx)⟩
    have h2 : ‖h τ - c'‖ ≤ s := by rw [← hhc, ← map_sub, hh.1]; exact hTc
    have h3 : ‖τ - c'‖ ≤ s :=
      (norm_sub_le_max_norm_sub τ (h τ) c').trans (max_le (by rw [norm_sub_rev]; linarith) h2)
    have h4 : LocalMonomialization.valDist w τ E < s'.toNNReal := by
      refine lt_of_le_of_lt hdc' ?_
      rw [← NNReal.coe_lt_coe, valuation_eq_norm, Real.coe_toNNReal _ (by linarith)]
      linarith
    obtain ⟨e0, he0, he0'⟩ := Henselization.HenselizationField.exists_mem_valuation_sub_lt_of_valDist_lt w τ E h4
    obtain ⟨a, haE₀, hea⟩ :=
      ((Henselization.HenselizationField.mem_henselization_iff w E₀).1 he0).2 _ (lt_of_le_of_lt zero_le he0')
    obtain ⟨e, he⟩ := haE₀
    refine ⟨a, e, he, ?_⟩
    have h5 : w (τ - a) < s'.toNNReal := by
      have := w.map_add (τ - e0) (e0 - a)
      rw [sub_add_sub_cancel] at this
      exact lt_of_le_of_lt this (max_lt he0' hea)
    have h6 := NNReal.coe_lt_coe.2 h5
    rw [valuation_eq_norm, Real.coe_toNNReal _ (by linarith)] at h6
    linarith

end Desingularization.LogResolution.AlgClosedValuedFields

end PerfectClosureApproximation

section IsometricEmbeddingExtension

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open Desingularization.LogResolution.AlgClosedValuedFields.FrobeniusPowerImage

theorem almostInvariantNearPerfectClosure_of_isometricEmbeddingExtends {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA1 : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      Henselization.IsTrivialOn k Ω w → LocalMonomialization.PowerApproximationOfStableDiscs k Ω w p)
    (hU : IsometricEmbeddingExtends.{u}) : AlmostInvariantNearPerfectClosure k p :=
  almostInvariantNearPerfectClosure_of_powerApproximationOfStableDiscs hA1 hU

end Desingularization.LogResolution.AlgClosedValuedFields

end IsometricEmbeddingExtension
