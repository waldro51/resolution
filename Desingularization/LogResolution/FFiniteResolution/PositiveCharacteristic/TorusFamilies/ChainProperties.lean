module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints

@[expose] public section

section ChainRelations

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem forall₂_exists_of_mem_left {α β : Type*} {r : α → β → Prop} {L : List α} {L' : List β} (h : List.Forall₂ r L L') {a : α}
    (ha : a ∈ L) : ∃ b ∈ L', r a b := by
  induction h with
  | nil => simp at ha
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, List.mem_cons.mpr (Or.inl rfl), hxy⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons.mpr (Or.inr hb), h⟩

theorem forall₂_exists_of_mem_right {α β : Type*} {r : α → β → Prop} {L : List α} {L' : List β} (h : List.Forall₂ r L L') {b : β}
    (hb : b ∈ L') : ∃ a ∈ L, r a b := by
  induction h with
  | nil => simp at hb
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hxy⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons.mpr (Or.inr ha), h⟩

theorem exists_forall₂_of_forall_exists {α β : Type*} {r : α → β → Prop} : ∀ (L : List α), (∀ a ∈ L, ∃ b, r a b) →
    ∃ L' : List β, List.Forall₂ r L L'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: L, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨L', hL'⟩ := exists_forall₂_of_forall_exists L (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    exact ⟨b :: L', List.Forall₂.cons hb hL'⟩

theorem pairwise_of_forall₂ {α β : Type*} {r : α → β → Prop} {P : α → α → Prop} {Q : β → β → Prop}
    (hPQ : ∀ a a' b b', r a b → r a' b' → P a a' → Q b b') {L : List α} {L' : List β}
    (h : List.Forall₂ r L L') (hP : L.Pairwise P) : L'.Pairwise Q := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons x y xs ys hxy hr ih =>
    rw [List.pairwise_cons] at hP ⊢
    refine ⟨fun b hb => ?_, ih hP.2⟩
    obtain ⟨a, ha, hab⟩ := forall₂_exists_of_mem_right hr hb
    exact hPQ x a y b hxy hab (hP.1 a ha)

theorem forall₂_exists_of_forall₂_forall₂ {α β γ : Type*} {r1 : α → β → Prop} {r2 : α → γ → Prop} {L : List α} {L1 : List β}
    {L2 : List γ} (h1 : List.Forall₂ r1 L L1) (h2 : List.Forall₂ r2 L L2) :
    List.Forall₂ (fun b c => ∃ a, r1 a b ∧ r2 a c) L1 L2 := by
  induction h1 generalizing L2 with
  | nil => cases h2; exact List.Forall₂.nil
  | @cons x y xs ys hxy _ ih =>
    cases h2 with
    | cons hxz hr => exact List.Forall₂.cons ⟨x, hxy, hxz⟩ (ih hr)

theorem forall₂_and_of_forall_mem {α β : Type*} {r : α → β → Prop} {P : α → Prop} {Q : β → Prop} {L1 : List α} {L2 : List β}
    (h : List.Forall₂ r L1 L2) (hP : ∀ a ∈ L1, P a) (hQ : ∀ b ∈ L2, Q b) :
    List.Forall₂ (fun a b => P a ∧ Q b ∧ r a b) L1 L2 := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons x y xs ys hxy _ ih =>
    exact List.Forall₂.cons ⟨hP x (List.mem_cons.mpr (Or.inl rfl)), hQ y (List.mem_cons.mpr (Or.inl rfl)), hxy⟩
      (ih (fun a ha => hP a (List.mem_cons.mpr (Or.inr ha))) (fun b hb => hQ b (List.mem_cons.mpr (Or.inr hb))))

variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨le_trans h2.1 h1.1, subset_trans h2.2 h1.2⟩

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := hVar.pt hW hR
  exact (hB.spec_iff.mp hA).1

theorem mem_at_iff_of_subset_variety (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W)
    (m : PresentationFamily V) {R : Subalgebra k K} {p : LocalPresentation k K} (hR : R ∈ W) :
    p ∈ m.presentationsAt R ↔ ∃ i, p = m.p i ∧ R ∈ spec (m.A i) := by
  constructor
  · rintro ⟨i, rfl, R₀, hR₀, hd⟩
    have hR₀W : R₀ ∈ W := hVW ((m.chart i).2.1 hR₀)
    have h := hVar.dom_eq hW hR hR₀W (isLocalSubalgebra_of_mem hB hVar hW hR) (dominates_refl R) hd
    exact ⟨i, rfl, by rw [h]; exact hR₀⟩
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i, rfl, R, hi, dominates_refl R⟩

theorem at_eq_of_dominates_of_subset_variety (hVar : VarietyProperties k) {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W)
    (m : PresentationFamily V) {R S : Subalgebra k K} (hR : R ∈ W) (hS : IsLocalSubalgebra S) (hd : Dominates S R) :
    m.presentationsAt S = m.presentationsAt R := by
  ext p
  constructor
  · rintro ⟨i, rfl, R₀, hR₀, hd0⟩
    have hR₀W : R₀ ∈ W := hVW ((m.chart i).2.1 hR₀)
    have h := hVar.dom_eq hW hR hR₀W hS hd hd0
    exact ⟨i, rfl, R, by rw [h]; exact hR₀, dominates_refl R⟩
  · rintro ⟨i, rfl, R₀, hR₀, hd0⟩
    exact ⟨i, rfl, R₀, hR₀, dominates_trans hd hd0⟩

theorem radius_eq_and_exists_isReparametrization (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (m : PresentationFamily V)
    {R : Subalgebra k K} {p p' : LocalPresentation k K} (hR : R ∈ V) (hp : p ∈ m.presentationsAt R) (hp' : p' ∈ m.presentationsAt R) :
    p.T = p'.T ∧ ∃ c, IsReparametrization R c ∧ ∀ f, p'.τ f = subst c (p.τ f) := by
  obtain ⟨i, rfl, hi⟩ := (mem_at_iff_of_subset_variety hB hVar hV subset_rfl m hR).mp hp
  obtain ⟨l, rfl, hl⟩ := (mem_at_iff_of_subset_variety hB hVar hV subset_rfl m hR).mp hp'
  exact m.compat i l R ⟨hi, hl⟩

theorem radius_eq_and_numVars_eq (hB : SubalgebraSpecProperties k) {V : BirationalSpace k K} (m : PresentationFamily V) (i l : m.ι) :
    (m.p i).T = (m.p l).T ∧ (m.p i).N = (m.p l).N := by
  have hi : (⊤ : Subalgebra k K) ∈ spec (m.A i) := hB.top (m.chart i).1.2.1
  have hl : (⊤ : Subalgebra k K) ∈ spec (m.A l) := hB.top (m.chart l).1.2.1
  obtain ⟨hT, c, ⟨-, hN, -⟩, -⟩ := m.compat i l ⊤ ⟨hi, hl⟩
  exact ⟨hT, hN.symm⟩

theorem preserves_and_radius_mem_of_mem_at (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W)
    (m : PresentationFamily V) {R : Subalgebra k K} {p : LocalPresentation k K} (hR : R ∈ W) (hp : p ∈ m.presentationsAt R) :
    Preserves p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw := by
  obtain ⟨i, rfl, hi⟩ := (mem_at_iff_of_subset_variety hB hVar hW hVW m hR).mp hp
  obtain ⟨-, -, halg, hgrp⟩ := m.chart i
  obtain ⟨hk, hT⟩ := hK.kalg halg
  have hloc := (hB.spec_iff.mp hi).2
  exact ⟨hK.kloc (m.p i).τ (m.p i).id0 hk hloc, hloc.1 hT, hgrp⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties

end ChainRelations

section RadicalSpan

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem spanIn_mono {R S : Subalgebra k K} (h : R ≤ S) {I : Set K} : spanIn R I ⊆ spanIn S I := by
  intro x hx
  change x ∈ Submodule.span R I at hx
  change x ∈ Submodule.span S I
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span S I).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S I).add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : S) • x := rfl
    rw [e]; exact (Submodule.span S I).smul_mem _ hx

theorem spanIn_subset {S : Subalgebra k K} {I : Set K} (h : I ⊆ S) : spanIn S I ⊆ S := by
  intro x hx
  change x ∈ Submodule.span S I at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]; exact S.mul_mem r.2 hx

theorem mem_radical_iff {S : Subalgebra k K} {I : Set K} (z : K) (hz : z ∈ S) :
    z ∈ radicalIn S I ↔ (⟨z, hz⟩ : S) ∈ Ideal.radical ((Submodule.span S I).comap (Algebra.linearMap S K) : Ideal S) := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, Submodule.mem_comap.mpr hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hz, n, Submodule.mem_comap.mp hn⟩

theorem spanIn_radical_subset {S : Subalgebra k K} {I : Set K} : spanIn S (radicalIn S I) ⊆ radicalIn S I := by
  intro x hx
  change x ∈ Submodule.span S (radicalIn S I) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact (mem_radical_iff 0 S.zero_mem).mpr (Ideal.radical _).zero_mem
  | add x y _ _ hx hy =>
    exact (mem_radical_iff (x + y) (S.add_mem hx.1 hy.1)).mpr
      ((Ideal.radical _).add_mem ((mem_radical_iff x hx.1).mp hx) ((mem_radical_iff y hy.1).mp hy))
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]
    exact (mem_radical_iff _ (S.mul_mem r.2 hx.1)).mpr ((Ideal.radical _).mul_mem_left r ((mem_radical_iff x hx.1).mp hx))

theorem subset_radical {S : Subalgebra k K} {I : Set K} (h : I ⊆ S) : I ⊆ radicalIn S I := fun x hx =>
  ⟨h hx, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩

theorem radical_mono {R S : Subalgebra k K} (h : R ≤ S) {I I' : Set K} (hI : spanIn S I ⊆ spanIn S I') :
    radicalIn R I ⊆ radicalIn S I' := by
  rintro x ⟨hx, n, hn⟩
  exact ⟨h hx, n, hI (spanIn_mono h hn)⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties

end RadicalSpan

section ChainWords

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_mem_at {V : BirationalSpace k K} (m : PresentationFamily V) {R : Subalgebra k K} (hR : R ∈ V) : ∃ p, p ∈ m.presentationsAt R := by
  obtain ⟨i, hi⟩ := m.cover R hR
  exact ⟨m.p i, i, rfl, R, hi, dominates_refl R⟩

theorem at_subset_at_of_mem_spec (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (m : PresentationFamily V)
    {R ξ : Subalgebra k K} (hR : R ∈ V) (hξ : ξ ∈ spec R) : m.presentationsAt R ⊆ m.presentationsAt ξ := by
  intro p hp
  obtain ⟨i, rfl, hi⟩ := (mem_at_iff_of_subset_variety hB hVar hV subset_rfl m hR).mp hp
  exact ⟨i, rfl, ξ, hB.trans hi hξ, dominates_refl ξ⟩

theorem exists_wordAt_of_mem {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ l, c.IsPresentationWordAt R l := by
  obtain ⟨L, hL⟩ := exists_forall₂_of_forall_exists (r := fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M (fun m _ => exists_mem_at m hR)
  exact ⟨c.tor :: L, L, rfl, hL⟩

theorem mem_and_wellFormed_of_wordAt {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R : Subalgebra k K} {l : List (LocalPresentation k K)}
    (hR : R ∈ V) (hl : c.IsPresentationWordAt R l) :
    (∀ p ∈ l, IsMember c R p) ∧ IsAdmissibleWord R c.blk l ∧ c.tor ∈ l ∧ ∀ m ∈ c.M, ∃ p ∈ l, p ∈ m.presentationsAt R := by
  obtain ⟨l', rfl, h2⟩ := hl
  have h3 := List.forall₂_drop c.blk h2
  have h4 := List.forall₂_take c.blk h2
  refine ⟨?_, ?_, List.mem_cons.mpr (Or.inl rfl), ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl rfl
    · obtain ⟨m, hm, hpm⟩ := forall₂_exists_of_mem_right h2 hp
      exact Or.inr ⟨m, hm, hpm⟩
  · show (l'.drop c.blk).Pairwise (PresentationsCommute R) ∧ (∀ p ∈ c.tor :: l'.take c.blk, ∀ q ∈ l'.drop c.blk, PresentationsCommute R p q) ∧
      (0 < c.blk → ∀ p ∈ c.tor :: l'.take c.blk, AbsorbsBySubstitution (c.tor :: l'.take c.blk) p)
    refine ⟨pairwise_of_forall₂ (fun m m' p q hp hq hmm => hmm R hR p hp q hq) h3 c.comm, fun p hp q hq => ?_,
      fun hb => c.abs hb R hR _ h4⟩
    obtain ⟨m', hm', hqm'⟩ := forall₂_exists_of_mem_right h3 hq
    rcases List.mem_cons.mp hp with rfl | hp
    · exact c.commT m' (List.mem_of_mem_drop hm') R hR q hqm'
    · obtain ⟨m, hm, hpm⟩ := forall₂_exists_of_mem_right h4 hp
      exact c.commB m hm m' hm' R hR p hpm q hqm'
  · intro m hm
    obtain ⟨p, hp, hpm⟩ := forall₂_exists_of_mem_left h2 hm
    exact ⟨p, List.mem_cons.mpr (Or.inr hp), hpm⟩

theorem exists_wordAt_containing {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R : Subalgebra k K} {p : LocalPresentation k K}
    (hR : R ∈ V) (hp : IsMember c R p) : ∃ l, c.IsPresentationWordAt R l ∧ p ∈ l := by
  classical
  rcases hp with rfl | ⟨m0, hm0, hpm⟩
  · obtain ⟨l, hl⟩ := exists_wordAt_of_mem c hR
    exact ⟨l, hl, (mem_and_wellFormed_of_wordAt c hR hl).2.2.1⟩
  · obtain ⟨L, hL⟩ := exists_forall₂_of_forall_exists (r := fun (m : PresentationFamily V) q => q ∈ m.presentationsAt R ∧ (m = m0 → q = p)) c.M
      (fun m _ => by
        by_cases h : m = m0
        · subst h; exact ⟨p, hpm, fun _ => rfl⟩
        · obtain ⟨q, hq⟩ := exists_mem_at m hR
          exact ⟨q, hq, fun h' => absurd h' h⟩)
    obtain ⟨q, hq, -, hqp⟩ := forall₂_exists_of_mem_left hL hm0
    refine ⟨c.tor :: L, ⟨L, rfl, hL.imp fun _ _ h => h.1⟩, ?_⟩
    rw [← hqp rfl]
    exact List.mem_cons.mpr (Or.inr hq)

theorem coeffSpan_subset_of_mem_presentationsAt (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hA : PowerSeriesMapProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (m : PresentationFamily V)
    {R S : Subalgebra k K} {p p' : LocalPresentation k K} (hR : R ∈ V) (hRS : R ≤ S) (hp : p ∈ m.presentationsAt R) (hp' : p' ∈ m.presentationsAt R)
    (I : Set K) : coeffSpan S p'.τ I ⊆ coeffSpan S p.τ I := by
  obtain ⟨-, c, hc, hf⟩ := radius_eq_and_exists_isReparametrization hB hVar hV m hR hp hp'
  exact hA.coeffSpan_subst_subset (fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2⟩) hf

theorem coeffSpan_wordExpansion_subset_of_isPresentationWordAt (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hA : PowerSeriesMapProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}
    (hV : IsNormalSeparatedVariety V) (c : PresentationChain F V) {R S : Subalgebra k K} {l l' : List (LocalPresentation k K)} (hR : R ∈ V) (hRS : R ≤ S)
    (hl : ∀ p ∈ l, Preserves p.τ S) (hl' : ∀ p ∈ l', Preserves p.τ S) (h1 : c.IsPresentationWordAt R l) (h2 : c.IsPresentationWordAt R l')
    (I : Set K) : coeffSpan S (wordExpansion l').τ I ⊆ coeffSpan S (wordExpansion l).τ I := by
  obtain ⟨L1, rfl, hL1⟩ := h1
  obtain ⟨L2, rfl, hL2⟩ := h2
  apply hA.coeffSpan_expansionOfList_congr
  refine List.Forall₂.cons ⟨hl _ (List.mem_cons.mpr (Or.inl rfl)), hl' _ (List.mem_cons.mpr (Or.inl rfl)),
    fun _ => subset_rfl⟩ ?_
  refine (forall₂_and_of_forall_mem (forall₂_exists_of_forall₂_forall₂ hL1 hL2) (fun p hp => hl p (List.mem_cons.mpr (Or.inr hp)))
    (fun p hp => hl' p (List.mem_cons.mpr (Or.inr hp)))).imp ?_
  rintro p p' ⟨hp, hp', m, hpm, hpm'⟩
  exact ⟨hp, hp', fun J => coeffSpan_subset_of_mem_presentationsAt hB hVar hA hV m hR hRS hpm hpm' J⟩

theorem preserves_and_coefIn_of_mem_at (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hA : PowerSeriesMapProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (m : PresentationFamily V)
    {R S : Subalgebra k K} {p p' : LocalPresentation k K} {I : Set K} (hR : R ∈ V) (hRS : R ≤ S) (hp : p ∈ m.presentationsAt R)
    (hp' : p' ∈ m.presentationsAt R) : (Preserves p.τ (spanIn S I) → Preserves p'.τ (spanIn S I)) ∧
    ∀ f, HasCoeffsIn (spanIn S I) (p.τ f) → HasCoeffsIn (spanIn S I) (p'.τ f) := by
  obtain ⟨-, c, hc, hf⟩ := radius_eq_and_exists_isReparametrization hB hVar hV m hR hp hp'
  have hnc : HasZeroConstantCoeffIn S c := fun i => ⟨fun d => hRS ((hc.1 i).1 d), (hc.1 i).2⟩
  have h2 : ∀ f, HasCoeffsIn (spanIn S I) (p.τ f) → HasCoeffsIn (spanIn S I) (p'.τ f) := fun f h => by
    rw [hf]; exact hA.coefIn_subst hnc h
  exact ⟨fun hk f hfI => h2 f (hk f hfI), h2⟩

theorem preserves_and_radius_mem_of_mem (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) {j} {F : TorusVarietyWithBoundary k K j}
    {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W) (c : PresentationChain F V) (hInv : F.G.IsCoveredByGradedCharts V)
    {R : Subalgebra k K} {p : LocalPresentation k K} (hRV : R ∈ V) (hp : IsMember c R p) : Preserves p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw := by
  rcases hp with rfl | ⟨m, -, hpm⟩
  · refine ⟨hT.keeps_sp c.isTor hInv R hRV, ?_, hT.grp c.isTor⟩
    rw [c.isTor.1]; exact R.one_mem
  · exact preserves_and_radius_mem_of_mem_at hB hVar hK hW hVW m (hVW hRV) hpm

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties

end ChainWords

section ChainStabilization

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_radicalIn_and_isUnitMultiple_of_stabilizes (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hIcl : IntegralClosureProperties k) (hIdealSheafProperties : IdealSheafProperties k)
    {j} {F : TorusVarietyWithBoundary k K j} {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : IsOpenIn V W) (c : PresentationChain F V)
    (hInv : F.G.IsCoveredByGradedCharts V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) (hJinv : F.G.IsHomogeneousIdeal V J)
    (hst : ∀ m ∈ c.M, m.StabilizesIdeal V J) {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K} (hp : IsMember c R p) :
    (∀ f ∈ J R, HasCoeffsIn (radicalIn R (J R)) (p.τ f)) ∧ ∀ m ∈ monomials J R, IsUnitMultiple R p.τ m := by
  obtain ⟨hJR, -, T, -, ⟨f0, hf0T, hf0⟩, hJT⟩ := hIdealSheafProperties.at_pt ⟨subset_rfl, hVW.2⟩ hJ hR
  have hpt : IsPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := hVW.2 R hR
    exact ⟨A, hA, hRA⟩
  have hnorm : IsNormal R := (hB.pt hpt).2.1
  have hf0J : f0 ∈ J R := by rw [hJT]; exact Submodule.subset_span hf0T
  have h1 : ∀ f ∈ J R, HasCoeffsIn (radicalIn R (J R)) (p.τ f) := by
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · have hk := (hT.invIdl_iff c.isTor hInv hJ).mp hJinv R hR
      intro f hf d
      exact subset_radical hJR (hk f hf d)
    · intro f hf d
      exact hIcl.sub hnorm hJR (hst m hm R hR p hpm f hf d)
  refine ⟨h1, fun m hm => ?_⟩
  have hkp := (preserves_and_radius_mem_of_mem hB hVar hK hT hW hVW.1 c hInv hR hp).1
  exact hK.kmono p.τ p.id0 hpt hkp hJR ⟨f0, hf0J, hf0⟩ h1 hm.1 hm.2.1 hm.2.2

theorem inv_pullback_and_coefIn_radical (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hIcl : IntegralClosureProperties k) (hIdealSheafProperties : IdealSheafProperties k)
    (hMod : ModelProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V W : BirationalSpace k K} (c : PresentationChain F V) (hWm : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) (hInv : F.G.IsCoveredByGradedCharts V) :
    IsStable c V (pullback F.X F.π) ∧ ∀ R ∈ V, ∀ p, IsMember c R p →
      (∀ f ∈ pullback F.X F.π R, HasCoeffsIn (radicalIn R (pullback F.X F.π R)) (p.τ f)) ∧
      ∀ m ∈ monomials (pullback F.X F.π) R, IsUnitMultiple R p.τ m := by
  obtain ⟨hW, -, -, hQ, -⟩ := hMod.var hWm
  have hJ : IsCoherentIdeal V (pullback F.X F.π) := fun A hA hAV => hQ.1 A hA (hAV.trans hVW.1)
  have hJinv : F.G.IsHomogeneousIdeal V (pullback F.X F.π) := fun A hA hAi hAV => hQ.2.1 A hA hAi (hAV.trans hVW.1)
  exact ⟨⟨hJ, hJinv, c.πst⟩, fun R hR p hp =>
    hasCoeffsIn_radicalIn_and_isUnitMultiple_of_stabilizes hB hVar hK hT hIcl hIdealSheafProperties hW hVW c hInv hJ hJinv c.πst hR hp⟩

theorem eqv_and_eqv_normalizedBlowup (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) {j} {F : TorusVarietyWithBoundary k K j}
    {V : BirationalSpace k K} (c : PresentationChain F V) {J : IdealSheaf k K} (hV : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hI : IsStable c V J) :
    IsEquivariant c V ∧ IsEquivariant c (normalizedBlowup V J) := by
  obtain ⟨hJ, hJinv, hst⟩ := hI
  refine ⟨fun R hR p hp => (preserves_and_radius_mem_of_mem hB hVar hK hT hV subset_rfl c hInv hR hp).1, ?_⟩
  intro R' hR' p hp
  rcases hp with rfl | ⟨m, hm, i, rfl, R₀, hR₀, hd⟩
  · exact hT.keeps_sp c.isTor ((hNormalizedBlowupProperties.var hV hJ).2.2.2 F.G hInv hJinv) R' hR'
  · obtain ⟨hA, hAV, halg, -⟩ := m.chart i
    obtain ⟨S, hSfin, hSA, -, hSJ⟩ := hJ (m.A i) hA hAV
    have hAR' : m.A i ≤ R' := le_trans (hB.spec_iff.mp hR₀).2.1 hd.1
    obtain ⟨s, hs, hs0, hR'b⟩ := (hNormalizedBlowupProperties.charts hV hAV ⟨hSA, hSJ⟩).mp ⟨hR', hAR'⟩
    obtain ⟨hkA, -⟩ := hK.kalg halg
    have hcond : ∀ R ∈ spec (m.A i), ∀ f ∈ S, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R S)) ((m.p i).τ f) := by
      intro R hR f hf
      have h := hst m hm R (hAV hR) (m.p i) ⟨i, rfl, R, hR, dominates_refl R⟩ f
        (by rw [hSJ R hR]; exact Submodule.subset_span hf)
      rw [hSJ R hR] at h
      exact h
    have hkb := (hK.preserves_normalizedBlowupChart (m.p i).τ (m.p i).id0 hA hkA hSfin hSA hs hs0 hcond).1
    exact hK.kloc (m.p i).τ (m.p i).id0 hkb (hB.spec_iff.mp hR'b).2

theorem hasCoeffsIn_radicalIn_and_isUnitMultiple_of_dominates (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hIcl : IntegralClosureProperties k) (hIdealSheafProperties : IdealSheafProperties k)
    (hMod : ModelProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V W : BirationalSpace k K} (c : PresentationChain F V) (hWm : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) (hInv : F.G.IsCoveredByGradedCharts V) (S : Subalgebra k K) (hS : IsPoint S)
    (hRd : ∃ R ∈ V, Dominates S R) (p : LocalPresentation k K) (hp : IsMember c S p) (hkS : Preserves p.τ S) :
    (∀ f ∈ pullback F.X F.π S, HasCoeffsIn (radicalIn S (pullback F.X F.π S)) (p.τ f)) ∧
      ∀ m ∈ monomials (pullback F.X F.π) S, IsUnitMultiple S p.τ m := by
  obtain ⟨R, hR, hd⟩ := hRd
  obtain ⟨hW, -, hMW, -, -⟩ := hMod.var hWm
  have hSloc : IsLocalSubalgebra S := (hB.pt hS).1
  have hpR : IsMember c R p := by
    rcases hp with h | ⟨m, hm, hpm⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, by rw [← at_eq_of_dominates_of_subset_variety hVar hW hVW.1 m (hVW.1 hR) hSloc hd]; exact hpm⟩
  have hpi := inv_pullback_and_coefIn_radical hB hVar hK hT hIcl hIdealSheafProperties hMod c hWm hVW hInv
  obtain ⟨h1, -⟩ := hpi.2 R hR p hpR
  obtain ⟨hJR, -, T, -, ⟨f0, hf0T, hf0⟩, hJT⟩ := hIdealSheafProperties.at_pt ⟨subset_rfl, hVW.2⟩ hpi.1.1 hR
  have hJS : pullback F.X F.π S = spanIn S (pullback F.X F.π R) := by
    rw [← hIdealSheafProperties.pull_pull F.var hW hMW.1 hSloc ⟨R, hVW.1 hR, hd⟩]
    exact hIdealSheafProperties.pull_at hW (hVW.1 hR) hSloc hd
  have hsub : spanIn S (pullback F.X F.π R) ⊆ spanIn S (pullback F.X F.π S) := fun x hx => by
    rw [hJS]; exact Submodule.subset_span hx
  have h2 : ∀ f ∈ pullback F.X F.π R, HasCoeffsIn (spanIn S (radicalIn S (pullback F.X F.π S))) (p.τ f) := fun f hf d =>
    Submodule.subset_span (radical_mono hd.1 hsub (h1 f hf d))
  have h3 : ∀ f ∈ pullback F.X F.π S, HasCoeffsIn (radicalIn S (pullback F.X F.π S)) (p.τ f) := by
    intro f hf d
    rw [hJS] at hf
    exact spanIn_radical_subset (hK.kspan p.τ hkS h2 f hf d)
  refine ⟨h3, fun m hm => ?_⟩
  have hJSS : pullback F.X F.π S ⊆ S := by
    rw [hJS]; exact spanIn_subset (fun x hx => hd.1 (hJR hx))
  have hf0S : f0 ∈ pullback F.X F.π S := by
    rw [hJS]; exact Submodule.subset_span (by rw [hJT]; exact Submodule.subset_span hf0T)
  exact hK.kmono p.τ p.id0 hS hkS hJSS ⟨f0, hf0S, hf0⟩ h3 hm.1 hm.2.1 hm.2.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties

end ChainStabilization

section ChainProperties

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem chainProperties_of_preservationProperties (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hMod : ModelProperties k)
    (hA : PowerSeriesMapProperties k) (hT : TorusPresentationProperties k) (hK : PreservationProperties k) : ChainProperties k where
  at_iff := by
    intro K _ _ V m R p hV hR
    exact mem_at_iff_of_subset_variety hB hVar hV subset_rfl m hR
  at_ne := by
    intro K _ _ V m R _ hR
    exact exists_mem_at m hR
  at_dom := by
    intro K _ _ V m R S hV hR hS hd
    exact at_eq_of_dominates_of_subset_variety hVar hV subset_rfl m hR hS hd
  at_gen := by
    intro K _ _ V m R ξ hV hR hξ
    exact at_subset_at_of_mem_spec hB hVar hV m hR hξ
  at_rep := by
    intro K _ _ V m R p p' hV hR hp hp'
    exact radius_eq_and_exists_isReparametrization hB hVar hV m hR hp hp'
  T_eq := by
    intro K _ _ V m i l
    exact radius_eq_and_numVars_eq hB m i l
  mapsCoeffsInto_of_isMember := by
    intro K _ _ j F V c R p hV hInv hR hp
    exact preserves_and_radius_mem_of_mem hB hVar hK hT hV subset_rfl c hInv hR hp
  word_ex := by
    intro K _ _ j F V c R _ hR
    exact exists_wordAt_of_mem c hR
  word_ok := by
    intro K _ _ j F V c R l hR hl
    exact mem_and_wellFormed_of_wordAt c hR hl
  word_with := by
    intro K _ _ j F V c R p _ hR hp
    exact exists_wordAt_containing c hR hp
  wordAt_eq := by
    intro K _ _ j F V c R S l l' hV hR hRS hl hl' h1 h2 I
    exact Set.Subset.antisymm (coeffSpan_wordExpansion_subset_of_isPresentationWordAt hB hVar hA hV c hR hRS hl' hl h2 h1 I)
      (coeffSpan_wordExpansion_subset_of_isPresentationWordAt hB hVar hA hV c hR hRS hl hl' h1 h2 I)
  keeps_rep := by
    intro K _ _ V m R S p p' I hV hR hRS hp hp'
    exact preserves_and_coefIn_of_mem_at hB hVar hA hV m hR hRS hp hp'
  pi := by
    intro K _ _ j F V W c hWm hVW hInv
    exact inv_pullback_and_coefIn_radical hB hVar hK hT hIcl hIdealSheafProperties hMod c hWm hVW hInv
  isEquivariant_and_blowup_of_isStable := by
    intro K _ _ j F V c J hV hInv hI
    exact eqv_and_eqv_normalizedBlowup hB hVar hK hT hNormalizedBlowupProperties c hV hInv hI
  mono_eqv := by
    intro K _ _ j F V W c hWm hVW hInv
    exact hasCoeffsIn_radicalIn_and_isUnitMultiple_of_dominates hB hVar hK hT hIcl hIdealSheafProperties hMod c hWm hVW hInv

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end ChainProperties
