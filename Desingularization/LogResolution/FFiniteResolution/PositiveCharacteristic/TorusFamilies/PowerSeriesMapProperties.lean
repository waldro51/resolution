module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansion
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan

@[expose] public section

section CoeffSpanProperties

section HasCoeffsInSpan

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ spanIn R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem hasCoeffsIn_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_one {R : Subalgebra k K} : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_pow {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (n : ℕ) :
    HasCoeffsIn (R : Set K) (F ^ n) := by
  induction n with
  | zero => simpa using (hasCoeffsIn_one (R := R) (σ := σ))
  | succ n ih =>
    rw [pow_succ]
    exact hasCoeffsIn_mul ih hF

theorem hasCoeffsIn_finsuppProd_pow {R : Subalgebra k K} {c : σ → MvPowerSeries σ' K} (hc : ∀ s, HasCoeffsIn (R : Set K) (c s))
    (d : σ →₀ ℕ) : HasCoeffsIn (R : Set K) (d.prod fun s n => c s ^ n) := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun F => HasCoeffsIn (R : Set K) F) (fun _ _ => hasCoeffsIn_mul) hasCoeffsIn_one
    fun s _ => hasCoeffsIn_pow (hc s) _

theorem hasCoeffsIn_spanIn_mul {R : Subalgebra k K} {S : Set K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (spanIn R S) G) : HasCoeffsIn (spanIn R S) (F * G) := by
  classical
  intro d
  rw [coeff_mul, mem_spanIn_iff_mem_span]
  refine Submodule.sum_mem _ fun p _ => ?_
  exact Submodule.smul_mem (Submodule.span R S) (⟨_, hF p.1⟩ : R) (hG p.2)

theorem finsum_mem_spanIn {R : Subalgebra k K} {S : Set K} {ι : Type*} (f : ι → K)
    (hf : ∀ i, f i ∈ spanIn R S) : (∑ᶠ i, f i) ∈ spanIn R S := by
  classical
  rw [finsum_def]
  split_ifs
  · exact Submodule.sum_mem _ fun i _ => hf i
  · exact Submodule.zero_mem _

theorem hasCoeffsIn_spanIn_subst [Finite σ] {R : Subalgebra k K} {S : Set K} {c : σ → MvPowerSeries σ' K}
    {F : MvPowerSeries σ K} (hc : HasZeroConstantCoeffIn (R : Set K) c) (hF : HasCoeffsIn (spanIn R S) F) :
    HasCoeffsIn (spanIn R S) (subst c F) := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero fun s => (hc s).2
  intro e
  rw [coeff_subst ha]
  refine finsum_mem_spanIn _ fun d => ?_
  have hp : coeff e (d.prod fun s n => c s ^ n) ∈ R := hasCoeffsIn_finsuppProd_pow (fun s => (hc s).1) d e
  rw [mem_spanIn_iff_mem_span, smul_eq_mul, mul_comm]
  exact Submodule.smul_mem (Submodule.span R S) (⟨_, hp⟩ : R) (hF d)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans

end HasCoeffsInSpan

section CoeffSetCompExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem subset_coeffSpan_of_isConstantCoeffSection {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K} (h : IsConstantCoeffSection τ) :
    I ⊆ coeffSpan R τ I := by
  intro f hf
  apply Submodule.subset_span
  exact ⟨f, hf, 0, by rw [coeff_zero_eq_constantCoeff_apply, h f]⟩

theorem coeffSet_mono {τ : K → MvPowerSeries σ K} {I J : Set K} (h : I ⊆ J) : coeffSet τ I ⊆ coeffSet τ J :=
  fun _ ⟨f, hf, d, e⟩ => ⟨f, h hf, d, e⟩

theorem coeffSpan_subset_coeffSpan {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I J : Set K} (h : I ⊆ J) :
    coeffSpan R τ I ⊆ coeffSpan R τ J :=
  fun _ hx => Submodule.span_mono (coeffSet_mono h) hx

theorem coeffSpan_subset_spanIn_of_coeffSet_subset {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I X : Set K}
    (h : coeffSet τ I ⊆ spanIn R X) : coeffSpan R τ I ⊆ spanIn R X :=
  fun _ hx => (Submodule.span_le (p := Submodule.span R X)).mpr h hx

theorem coeffSet_subset_coeffSpan {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K} :
    coeffSet τ I ⊆ coeffSpan R τ I := Submodule.subset_span

theorem spanIn_mono_of_le {R R' : Subalgebra k K} (h : R ≤ R') (X : Set K) : spanIn R X ⊆ spanIn R' X := by
  intro x hx
  rw [mem_spanIn_iff_mem_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨r, h r.2⟩ : R') • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem hasCoeffsIn_coeffSpan_of_mem_spanIn (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {S : Set K} (hk : Preserves τ (R : Set K))
    {f : K} (hf : f ∈ spanIn R S) : HasCoeffsIn (coeffSpan R τ S) (τ f) := by
  rw [mem_spanIn_iff_mem_span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro d; exact Submodule.subset_span ⟨x, hx, d, rfl⟩
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e, map_mul]
    exact hasCoeffsIn_spanIn_mul (hk r r.2) hx

theorem coeffSpan_spanIn_eq_of_le_of_preserves {R R' : Subalgebra k K} (τ : PowerSeriesHom k K σ) {S : Set K} (hk : Preserves τ (R' : Set K))
    (hR : R ≤ R') : coeffSpan R' τ (spanIn R' S) = coeffSpan R' τ S ∧ spanIn R' (coeffSpan R τ S) = coeffSpan R' τ S := by
  constructor
  · apply Set.Subset.antisymm
    · apply coeffSpan_subset_spanIn_of_coeffSet_subset
      rintro _ ⟨f, hf, d, rfl⟩
      exact hasCoeffsIn_coeffSpan_of_mem_spanIn τ hk hf d
    · exact coeffSpan_subset_coeffSpan Submodule.subset_span
  · apply Set.Subset.antisymm
    · intro x hx
      exact (Submodule.span_le (p := Submodule.span R' (coeffSet τ S))).mpr
        (spanIn_mono_of_le hR _) hx
    · intro x hx
      exact Submodule.span_mono (Submodule.subset_span (R := R)) hx

theorem coeffSet_compExpansion (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) (I : Set K) :
    coeffSet (compExpansion τ₁ τ₂) I = coeffSet τ₁ (coeffSet τ₂ I) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, d, rfl⟩
    exact ⟨_, ⟨f, hf, _, rfl⟩, _, rfl⟩
  · rintro _ ⟨_, ⟨f, hf, e', rfl⟩, e, rfl⟩
    refine ⟨f, hf, Finsupp.sumFinsuppEquivProdFinsupp.symm (e, e'), ?_⟩
    show _ = coeff _ (τ₁ (coeff _ (τ₂ f)))
    rw [Equiv.apply_symm_apply]

theorem coeffSpan_compExpansion_eq_coeffSpan_coeffSpan {R : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ) (τ₂ : K → MvPowerSeries σ' K)
    {I : Set K} (hk : Preserves τ₁ (R : Set K)) : coeffSpan R (compExpansion τ₁ τ₂) I = coeffSpan R τ₁ (coeffSpan R τ₂ I) := by
  show spanIn R (coeffSet (compExpansion τ₁ τ₂) I) = coeffSpan R τ₁ (spanIn R (coeffSet τ₂ I))
  rw [(coeffSpan_spanIn_eq_of_le_of_preserves τ₁ hk le_rfl).1, coeffSet_compExpansion]
  rfl

theorem coeffSpan_subset_of_eq_subst [Finite σ] {R : Subalgebra k K} {τ : K → MvPowerSeries σ K}
    {τ' : K → MvPowerSeries σ' K} {c : σ → MvPowerSeries σ' K} {I : Set K} (hc : HasZeroConstantCoeffIn (R : Set K) c)
    (h : ∀ f, τ' f = subst c (τ f)) : coeffSpan R τ' I ⊆ coeffSpan R τ I := by
  apply coeffSpan_subset_spanIn_of_coeffSet_subset
  rintro _ ⟨f, hf, d, rfl⟩
  rw [h f]
  exact hasCoeffsIn_spanIn_subst hc (fun e => coeffSet_subset_coeffSpan ⟨f, hf, e, rfl⟩) d

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans

end CoeffSetCompExpansion

section CoeffSpanGroupLaw

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem hasCoeffsIn_X {R : Subalgebra k K} (i : σ) : HasCoeffsIn (R : Set K) (X i : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_C {R : Subalgebra k K} {a : K} (ha : a ∈ R) : HasCoeffsIn (R : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact R.zero_mem

theorem hasCoeffsIn_add {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F + G) := by
  intro d
  rw [map_add]
  exact R.add_mem (hF d) (hG d)

theorem hasCoeffsIn_zero {R : Subalgebra k K} : HasCoeffsIn (R : Set K) (0 : MvPowerSeries σ K) := by
  intro d
  rw [map_zero]
  exact R.zero_mem

theorem coeffSet_compExpansion_subset_sumComm (τ₂ : K → MvPowerSeries σ' K) (τ₁ : K → MvPowerSeries σ K) (I : Set K) :
    coeffSet (compExpansion τ₂ τ₁) I ⊆
      coeffSet (fun f => ((fun d => compExpansion τ₂ τ₁ f (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)) :
        MvPowerSeries (σ ⊕ σ') K)) I := by
  rintro _ ⟨f, hf, d, rfl⟩
  refine ⟨f, hf, Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d, ?_⟩
  have e : Finsupp.equivMapDomain (Equiv.sumComm σ σ') (Finsupp.equivMapDomain (Equiv.sumComm σ' σ) d) = d := by
    ext i
    cases i <;> simp [Finsupp.equivMapDomain_apply]
  show _ = compExpansion τ₂ τ₁ f _
  rw [e]
  rfl

theorem coeffSpan_coeffSpan_subset_swap [Finite σ] [Finite σ'] {R : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ)
    (τ₂ : PowerSeriesHom k K σ') {I : Set K} (h₁ : Preserves τ₁ (R : Set K)) (h₂ : Preserves τ₂ (R : Set K))
    (hc : SeriesCommute R τ₁ τ₂) : coeffSpan R τ₂ (coeffSpan R τ₁ I) ⊆ coeffSpan R τ₁ (coeffSpan R τ₂ I) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hc
  rw [← coeffSpan_compExpansion_eq_coeffSpan_coeffSpan τ₂ τ₁ h₂, ← coeffSpan_compExpansion_eq_coeffSpan_coeffSpan τ₁ τ₂ h₁]
  refine subset_trans (fun x hx => Submodule.span_mono (coeffSet_compExpansion_subset_sumComm τ₂ τ₁ I) hx) ?_
  refine coeffSpan_subset_of_eq_subst (c := Sum.elim (fun i => X (Sum.inl i)) g) ?_ (fun f => hg3 f)
  intro i
  cases i with
  | inl i => exact ⟨hasCoeffsIn_X _, constantCoeff_X _⟩
  | inr i =>
    refine ⟨(hg1 i).1, ?_⟩
    show constantCoeff (g i) = 0
    rw [← coeff_zero_eq_constantCoeff_apply]
    apply hg2 i 0
    ext j
    rfl

theorem coeffSpan_coeffSpan_subset_of_isGroupLaw {R : Subalgebra k K} (p : LocalPresentation k K) {I : Set K} (hk : Preserves p.τ (R : Set K))
    (hT : p.T ∈ R) (hg : p.IsGroupLaw) : coeffSpan R p.τ (coeffSpan R p.τ I) ⊆ coeffSpan R p.τ I := by
  rw [← coeffSpan_compExpansion_eq_coeffSpan_coeffSpan p.τ p.τ hk]
  refine coeffSpan_subset_of_eq_subst ?_ hg
  intro i
  refine ⟨hasCoeffsIn_add (hasCoeffsIn_add (hasCoeffsIn_X _) (hasCoeffsIn_X _)) ?_, ?_⟩
  · split_ifs
    · exact hasCoeffsIn_mul (hasCoeffsIn_mul (hasCoeffsIn_C hT) (hasCoeffsIn_X _)) (hasCoeffsIn_X _)
    · exact hasCoeffsIn_zero
  · beta_reduce
    split_ifs <;> simp

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans

end CoeffSpanGroupLaw

section WordExpansionCoeffSpan

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeffSpan_wordExpansion_nil {R : Subalgebra k K} (X : Set K) : coeffSpan R (wordExpansion ([] : List (LocalPresentation k K))).τ X = spanIn R X := by
  show spanIn R (coeffSet (fun f => (C f : MvPowerSeries Empty K)) X) = spanIn R X
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, d, rfl⟩
    have : d = 0 := by ext i; exact i.elim
    subst this
    rw [coeff_zero_C]
    exact hf
  · intro f hf
    exact ⟨f, hf, 0, by rw [coeff_zero_C]⟩

theorem coeffSpan_wordExpansion_cons {R : Subalgebra k K} (q : LocalPresentation k K) (l : List (LocalPresentation k K)) (hq : Preserves q.τ (R : Set K))
    (X : Set K) : coeffSpan R (wordExpansion (q :: l)).τ X = coeffSpan R q.τ (coeffSpan R (wordExpansion l).τ X) :=
  coeffSpan_compExpansion_eq_coeffSpan_coeffSpan q.τ (wordExpansion l).τ hq

theorem coeffSpan_expansion_spanIn {R : Subalgebra k K} (q : LocalPresentation k K) (hq : Preserves q.τ (R : Set K)) (X : Set K) :
    coeffSpan R q.τ (spanIn R X) = coeffSpan R q.τ X := (coeffSpan_spanIn_eq_of_le_of_preserves q.τ hq le_rfl).1

theorem spanIn_coeffSpan_expansion {R : Subalgebra k K} (q : LocalPresentation k K) (hq : Preserves q.τ (R : Set K)) (X : Set K) :
    spanIn R (coeffSpan R q.τ X) = coeffSpan R q.τ X := (coeffSpan_spanIn_eq_of_le_of_preserves q.τ hq le_rfl).2

theorem coeffSpan_wordExpansion_coeffSpan_subset {R : Subalgebra k K} (q : LocalPresentation k K) (hq : Preserves q.τ (R : Set K)) :
    ∀ l : List (LocalPresentation k K), (∀ r ∈ l, Preserves r.τ (R : Set K)) → (∀ r ∈ l, PresentationsCommute R q r) → ∀ X : Set K,
      coeffSpan R (wordExpansion l).τ (coeffSpan R q.τ X) ⊆ coeffSpan R q.τ (coeffSpan R (wordExpansion l).τ X)
  | [], _, _, X => by rw [coeffSpan_wordExpansion_nil, coeffSpan_wordExpansion_nil, spanIn_coeffSpan_expansion q hq, coeffSpan_expansion_spanIn q hq]
  | r :: l, hk, hc, X => by
    have hr := hk r (List.mem_cons_self ..)
    rw [coeffSpan_wordExpansion_cons r l hr, coeffSpan_wordExpansion_cons r l hr]
    refine subset_trans (coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_coeffSpan_subset q hq l (fun s hs => hk s (List.mem_cons_of_mem _ hs))
      (fun s hs => hc s (List.mem_cons_of_mem _ hs)) X)) ?_
    exact coeffSpan_coeffSpan_subset_swap q.τ r.τ hq hr (hc r (List.mem_cons_self ..))

theorem coeffSpan_wordExpansion_absorbs_left {R : Subalgebra k K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) → l.Pairwise (PresentationsCommute R) →
      ∀ p ∈ l, ∀ X : Set K, coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ X) ⊆ coeffSpan R (wordExpansion l).τ X
  | [], _, _, p, hp, _ => absurd hp List.not_mem_nil
  | q :: l, hh, hpw, p, hp, X => by
    have hq := hh q (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hpw
    rw [coeffSpan_wordExpansion_cons q l hq.1]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact coeffSpan_coeffSpan_subset_of_isGroupLaw p hq.1 hq.2.1 hq.2.2
    · have hpk := (hh p (List.mem_cons_of_mem _ hp')).1
      refine subset_trans (coeffSpan_coeffSpan_subset_swap q.τ p.τ hq.1 hpk (hpw.1 p hp')) ?_
      exact coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_absorbs_left l (fun s hs => hh s (List.mem_cons_of_mem _ hs)) hpw.2 p hp' X)

theorem coeffSpan_wordExpansion_absorbs_right {R : Subalgebra k K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) → l.Pairwise (PresentationsCommute R) →
      ∀ p ∈ l, ∀ X : Set K, coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ X) ⊆ coeffSpan R (wordExpansion l).τ X
  | [], _, _, p, hp, _ => absurd hp List.not_mem_nil
  | q :: l, hh, hpw, p, hp, X => by
    have hq := hh q (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hpw
    rw [coeffSpan_wordExpansion_cons q l hq.1, coeffSpan_wordExpansion_cons q l hq.1]
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine subset_trans (coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_coeffSpan_subset p hq.1 l (fun s hs => (hh s (List.mem_cons_of_mem _ hs)).1)
        hpw.1 X)) ?_
      exact coeffSpan_coeffSpan_subset_of_isGroupLaw p hq.1 hq.2.1 hq.2.2
    · exact coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_absorbs_right l (fun s hs => hh s (List.mem_cons_of_mem _ hs)) hpw.2 p hp' X)

theorem coeffSpan_wordExpansion_subset_of_pointwise {R : Subalgebra k K} (l l' : List (LocalPresentation k K))
    (h : List.Forall₂ (fun p p' : LocalPresentation k K => Preserves p.τ (R : Set K) ∧ Preserves p'.τ (R : Set K) ∧
      ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l') :
    ∀ I, coeffSpan R (wordExpansion l').τ I ⊆ coeffSpan R (wordExpansion l).τ I := by
  induction h with
  | nil => intro I; exact subset_rfl
  | cons hpp _ ih =>
    intro I
    rw [coeffSpan_wordExpansion_cons _ _ hpp.1, coeffSpan_wordExpansion_cons _ _ hpp.2.1]
    exact subset_trans (coeffSpan_subset_coeffSpan (ih I)) (hpp.2.2 _)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans

end WordExpansionCoeffSpan

section WordAbsorbsLetters

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def WordAbsorbsLetters (R : Subalgebra k K) (l : List (LocalPresentation k K)) : Prop :=
  ∀ p ∈ l, ∀ X : Set K, coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ X) ⊆ coeffSpan R (wordExpansion l).τ X ∧
    coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ X) ⊆ coeffSpan R (wordExpansion l).τ X

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  show ((Submodule.span R (Submodule.span R S : Set K) : Submodule R K) : Set K) = _
  rw [Submodule.span_eq]
  rfl

theorem spanIn_coeffSpan (R : Subalgebra k K) {σ : Type} (τ : K → MvPowerSeries σ K) (S : Set K) :
    spanIn R (coeffSpan R τ S) = coeffSpan R τ S := spanIn_spanIn R _

theorem coeffSpan_wordExpansion_spanIn {R : Subalgebra k K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ (R : Set K)) → ∀ S : Set K,
      coeffSpan R (wordExpansion l).τ (spanIn R S) = coeffSpan R (wordExpansion l).τ S
  | [], _, S => by rw [coeffSpan_wordExpansion_nil, coeffSpan_wordExpansion_nil, spanIn_spanIn]
  | q :: l, hk, S => by
    have hq := hk q (List.mem_cons_self ..)
    rw [coeffSpan_wordExpansion_cons q l hq, coeffSpan_wordExpansion_cons q l hq,
      coeffSpan_wordExpansion_spanIn l (fun s hs => hk s (List.mem_cons_of_mem _ hs)) S]

theorem coeffSpan_compExpansion_wordExpansion {R : Subalgebra k K} (l : List (LocalPresentation k K)) (hk : ∀ p ∈ l, Preserves p.τ (R : Set K))
    {σ : Type} (τ : K → MvPowerSeries σ K) (X : Set K) :
    coeffSpan R (compExpansion (wordExpansion l).τ τ) X = coeffSpan R (wordExpansion l).τ (coeffSpan R τ X) := by
  show spanIn R (coeffSet (compExpansion (wordExpansion l).τ τ) X) = coeffSpan R (wordExpansion l).τ (spanIn R (coeffSet τ X))
  rw [coeffSpan_wordExpansion_spanIn l hk, coeffSet_compExpansion]
  rfl

theorem hasZeroConstantCoeffIn_of_bot {R : Subalgebra k K} {σ σ' : Type} {c : σ → MvPowerSeries σ' K}
    (h : ∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (c i) ∧ constantCoeff (c i) = 0) :
    HasZeroConstantCoeffIn (R : Set K) c :=
  fun i => ⟨fun d => GlobalPresentations.mem_of_mem_primeSubfield_bot R ((h i).1 d), (h i).2⟩

theorem coeffSpan_absorbs_of_absorbsBySubstitution {R : Subalgebra k K} (l : List (LocalPresentation k K)) (hk : ∀ p ∈ l, Preserves p.τ (R : Set K))
    (p : LocalPresentation k K) (hp : Preserves p.τ (R : Set K)) (ha : AbsorbsBySubstitution l p) (X : Set K) :
    coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ X) ⊆ coeffSpan R (wordExpansion l).τ X ∧
      coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ X) ⊆ coeffSpan R (wordExpansion l).τ X := by
  have := (wordExpansion l).fin
  obtain ⟨⟨φ, hφ, hφe⟩, ⟨φ', hφ', hφ'e⟩⟩ := ha
  constructor
  · rw [← coeffSpan_compExpansion_eq_coeffSpan_coeffSpan p.τ (wordExpansion l).τ hp]
    exact coeffSpan_subset_of_eq_subst (hasZeroConstantCoeffIn_of_bot hφ') hφ'e
  · rw [← coeffSpan_compExpansion_wordExpansion l hk p.τ X]
    exact coeffSpan_subset_of_eq_subst (hasZeroConstantCoeffIn_of_bot hφ) hφe

theorem coeffSpan_wordExpansion_append {R : Subalgebra k K} :
    ∀ l₁ l₂ : List (LocalPresentation k K), (∀ p ∈ l₁, Preserves p.τ (R : Set K)) → ∀ X : Set K,
      coeffSpan R (wordExpansion (l₁ ++ l₂)).τ X = coeffSpan R (wordExpansion l₁).τ (coeffSpan R (wordExpansion l₂).τ X)
  | [], l₂, _, X => by rw [List.nil_append, coeffSpan_wordExpansion_nil, spanIn_coeffSpan]
  | q :: l₁, l₂, hk, X => by
    have hq := hk q (List.mem_cons_self ..)
    rw [List.cons_append, coeffSpan_wordExpansion_cons q _ hq, coeffSpan_wordExpansion_cons q _ hq,
      coeffSpan_wordExpansion_append l₁ l₂ (fun s hs => hk s (List.mem_cons_of_mem _ hs)) X]

theorem coeffSpan_coeffSpan_wordExpansion_subset {R : Subalgebra k K} (q : LocalPresentation k K) (hq : Preserves q.τ (R : Set K)) :
    ∀ l : List (LocalPresentation k K), (∀ r ∈ l, Preserves r.τ (R : Set K)) → (∀ r ∈ l, PresentationsCommute R r q) → ∀ Y : Set K,
      coeffSpan R q.τ (coeffSpan R (wordExpansion l).τ Y) ⊆ coeffSpan R (wordExpansion l).τ (coeffSpan R q.τ Y)
  | [], _, _, Y => by rw [coeffSpan_wordExpansion_nil, coeffSpan_wordExpansion_nil, coeffSpan_expansion_spanIn q hq, spanIn_coeffSpan_expansion q hq]
  | r :: l, hk, hc, Y => by
    have hr := hk r (List.mem_cons_self ..)
    rw [coeffSpan_wordExpansion_cons r l hr, coeffSpan_wordExpansion_cons r l hr]
    refine subset_trans (coeffSpan_coeffSpan_subset_swap r.τ q.τ hr hq (hc r (List.mem_cons_self ..))) ?_
    exact coeffSpan_subset_coeffSpan (coeffSpan_coeffSpan_wordExpansion_subset q hq l (fun s hs => hk s (List.mem_cons_of_mem _ hs))
      (fun s hs => hc s (List.mem_cons_of_mem _ hs)) Y)

theorem wordAbsorbsLetters_append {R : Subalgebra k K} (l₁ l₂ : List (LocalPresentation k K))
    (hh : ∀ p ∈ l₁ ++ l₂, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) (h₁ : WordAbsorbsLetters R l₁)
    (h₂ : l₂.Pairwise (PresentationsCommute R)) (hx : ∀ p ∈ l₁, ∀ q ∈ l₂, PresentationsCommute R p q) : WordAbsorbsLetters R (l₁ ++ l₂) := by
  have hk₁ : ∀ p ∈ l₁, Preserves p.τ (R : Set K) := fun p hp => (hh p (List.mem_append_left _ hp)).1
  have hh₂ : ∀ p ∈ l₂, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw :=
    fun p hp => hh p (List.mem_append_right _ hp)
  have hk₂ : ∀ p ∈ l₂, Preserves p.τ (R : Set K) := fun p hp => (hh₂ p hp).1
  intro p hp X
  rw [coeffSpan_wordExpansion_append l₁ l₂ hk₁, coeffSpan_wordExpansion_append l₁ l₂ hk₁]
  rcases List.mem_append.mp hp with hp | hp
  · refine ⟨(h₁ p hp _).1, ?_⟩
    exact subset_trans (coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_coeffSpan_subset p (hk₁ p hp) l₂ hk₂ (hx p hp) X)) (h₁ p hp _).2
  · refine ⟨?_, coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_absorbs_right l₂ hh₂ h₂ p hp X)⟩
    exact subset_trans (coeffSpan_coeffSpan_wordExpansion_subset p (hk₂ p hp) l₁ hk₁ (fun r hr => hx r hr p hp) _)
      (coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_absorbs_left l₂ hh₂ h₂ p hp X))

theorem wordAbsorbsLetters_singleton {R : Subalgebra k K} (p : LocalPresentation k K)
    (hp : Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) : WordAbsorbsLetters R [p] := by
  have hh : ∀ r ∈ [p], Preserves r.τ (R : Set K) ∧ r.T ∈ R ∧ r.IsGroupLaw := by
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact hp
  intro q hq X
  exact ⟨coeffSpan_wordExpansion_absorbs_left [p] hh (List.pairwise_singleton _ _) q hq X,
    coeffSpan_wordExpansion_absorbs_right [p] hh (List.pairwise_singleton _ _) q hq X⟩

theorem wordAbsorbsLetters_take_of_isAdmissibleWord {R : Subalgebra k K} (l : List (LocalPresentation k K))
    (hh : ∀ p ∈ l, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) {b : ℕ} (hw : IsAdmissibleWord R b l) :
    WordAbsorbsLetters R (l.take (b + 1)) := by
  have hh' : ∀ p ∈ l.take (b + 1), Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw :=
    fun p hp => hh p (List.mem_of_mem_take hp)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · cases l with
    | nil => intro p hp; simp at hp
    | cons q l =>
      show WordAbsorbsLetters R [q]
      exact wordAbsorbsLetters_singleton q (hh q (List.mem_cons_self ..))
  · intro p hp X
    exact coeffSpan_absorbs_of_absorbsBySubstitution _ (fun r hr => (hh' r hr).1) p (hh' p hp).1 (hw.2.2 hb p hp) X

theorem wordExpansion_absorbs_letters_of_isAdmissibleWord : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l : List (LocalPresentation k K)) {I : Set K},
    (∀ p ∈ l, Preserves p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw) → ∀ {b : ℕ}, IsAdmissibleWord R b l → ∀ p ∈ l,
    coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ I) ⊆ coeffSpan R (wordExpansion l).τ I ∧ coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ I) ⊆ coeffSpan R (wordExpansion l).τ I := by
  intro K _ _ R l I hh b hw p hp
  have key := wordAbsorbsLetters_append (l.take (b + 1)) (l.drop (b + 1))
    (by rw [List.take_append_drop]; exact hh) (wordAbsorbsLetters_take_of_isAdmissibleWord l hh hw) hw.1 hw.2.1
  rw [List.take_append_drop] at key
  exact key p hp I

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans

end WordAbsorbsLetters

section CoeffSpanProperties

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

theorem subset_coeffSpan : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K}, IsConstantCoeffSection τ →
    I ⊆ coeffSpan R τ I :=
  fun h => subset_coeffSpan_of_isConstantCoeffSection h

theorem coeffSpan_mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I J : Set K}, I ⊆ J →
    coeffSpan R τ I ⊆ coeffSpan R τ J :=
  fun h => coeffSpan_subset_coeffSpan h

theorem coeffSpan_spanIn_and_spanIn_coeffSpan_of_le : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R R' : Subalgebra k K} (τ : PowerSeriesHom k K σ) {S : Set K}, Preserves τ R' → R ≤ R' →
    coeffSpan R' τ (spanIn R' S) = coeffSpan R' τ S ∧ spanIn R' (coeffSpan R τ S) = coeffSpan R' τ S :=
  by intros; apply coeffSpan_spanIn_eq_of_le_of_preserves <;> assumption

theorem coeffSpan_compExpansion : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ) (τ₂ : K → MvPowerSeries σ' K)
    {I : Set K}, Preserves τ₁ R → coeffSpan R (compExpansion τ₁ τ₂) I = coeffSpan R τ₁ (coeffSpan R τ₂ I) :=
  by intros; apply coeffSpan_compExpansion_eq_coeffSpan_coeffSpan <;> assumption

theorem coeffSpan_subst_subset : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {τ : K → MvPowerSeries σ K}
    {τ' : K → MvPowerSeries σ' K} {c : σ → MvPowerSeries σ' K} {I : Set K}, HasZeroConstantCoeffIn R c →
    (∀ f, τ' f = subst c (τ f)) → coeffSpan R τ' I ⊆ coeffSpan R τ I :=
  fun hc h => coeffSpan_subset_of_eq_subst hc h

theorem coeffSpan_swap_subset_of_seriesCommute : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ)
    (τ₂ : PowerSeriesHom k K σ') {I : Set K}, Preserves τ₁ R → Preserves τ₂ R → SeriesCommute R τ₁ τ₂ →
    coeffSpan R τ₂ (coeffSpan R τ₁ I) ⊆ coeffSpan R τ₁ (coeffSpan R τ₂ I) :=
  by intros; apply coeffSpan_coeffSpan_subset_swap <;> assumption

theorem coeffSpan_idem_subset_of_isGroupLaw : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (p : LocalPresentation k K) {I : Set K}, Preserves p.τ R → p.T ∈ R → p.IsGroupLaw →
    coeffSpan R p.τ (coeffSpan R p.τ I) ⊆ coeffSpan R p.τ I :=
  by intros; apply coeffSpan_coeffSpan_subset_of_isGroupLaw <;> assumption

theorem coeffSpan_wordExpansion_absorbs_letter : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l : List (LocalPresentation k K)) {I : Set K},
    (∀ p ∈ l, Preserves p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw) → ∀ {b : ℕ}, IsAdmissibleWord R b l → ∀ p ∈ l,
    coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ I) ⊆ coeffSpan R (wordExpansion l).τ I ∧ coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ I) ⊆ coeffSpan R (wordExpansion l).τ I :=
  wordExpansion_absorbs_letters_of_isAdmissibleWord

theorem coeffSpan_wordExpansion_mono : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l l' : List (LocalPresentation k K)),
    List.Forall₂ (fun p p' : LocalPresentation k K => Preserves p.τ R ∧ Preserves p'.τ R ∧ ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l' →
    ∀ I, coeffSpan R (wordExpansion l').τ I ⊆ coeffSpan R (wordExpansion l).τ I :=
  fun l l' h => coeffSpan_wordExpansion_subset_of_pointwise l l' h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans

end CoeffSpanProperties

end CoeffSpanProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem powerSeriesMapProperties : PowerSeriesMapProperties k where
  exists_powerSeriesHom_compose := FlattenedPowerSeries.exists_algHom_compExpansion k
  dbl_move := FlattenedPowerSeries.isConstantCoeffSection_compExpansion_of_isConstantCoeffSection k
  dbl_keeps := FlattenedPowerSeries.preserves_compExpansion_of_preserves k
  word_hom := FlattenedPowerSeries.exists_algHom_wordExpansion k
  word_keeps := FlattenedPowerSeries.preserves_wordExpansion_of_zero_mem k
  word_scales := FlattenedPowerSeries.isUnitMultiple_wordExpansion k
  coefIn_mul := FlattenedPowerSeries.hasCoeffsIn_mul k
  coefIn_inv := FlattenedPowerSeries.hasCoeffsIn_inv_of_isUnit_constantCoeff k
  coefIn_subst := FlattenedPowerSeries.hasCoeffsIn_subst k
  subst_lin := FlattenedPowerSeries.subst_constantCoeff_and_coeff_single_one k
  subset_coeffSpan := CoefficientSpans.subset_coeffSpan k
  coeffSpan_mono := CoefficientSpans.coeffSpan_mono k
  coeffSpan_spanIn := CoefficientSpans.coeffSpan_spanIn_and_spanIn_coeffSpan_of_le k
  DD_dbl := CoefficientSpans.coeffSpan_compExpansion k
  coeffSpan_subst_subset := CoefficientSpans.coeffSpan_subst_subset k
  coeffSpan_coeffSpan_comm := CoefficientSpans.coeffSpan_swap_subset_of_seriesCommute k
  coeffSpan_coeffSpan_subset_of_isGroupLaw := CoefficientSpans.coeffSpan_idem_subset_of_isGroupLaw k
  coeffSpan_expansionOfList := CoefficientSpans.coeffSpan_wordExpansion_absorbs_letter k
  coeffSpan_expansionOfList_congr := CoefficientSpans.coeffSpan_wordExpansion_mono k

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
