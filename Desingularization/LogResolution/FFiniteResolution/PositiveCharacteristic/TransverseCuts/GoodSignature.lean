module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MulSumPowIdealCoherence

@[expose] public section

section ComapSpan

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def comapSpan (R : Subalgebra k K) (J : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R J)

lemma mem_comapSpan_iff {R : Subalgebra k K} {J : Set K} (x : R) : x ∈ comapSpan R J ↔ (x : K) ∈ spanIn R J := Iff.rfl

lemma mem_radicalIn_iff {R : Subalgebra k K} {J : Set K} {f : K} :
    f ∈ radicalIn R J ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (comapSpan R J).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, (mem_comapSpan_iff _).2 (by simpa using hn)⟩
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, by simpa [mem_comapSpan_iff] using hn⟩

lemma spanIn_subset_radicalIn {R : Subalgebra k K} {S J : Set K} (h : S ⊆ radicalIn R J) : spanIn R S ⊆ radicalIn R J := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact mem_radicalIn_iff.2 ⟨zero_mem _, Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := mem_radicalIn_iff.1 hx
    obtain ⟨hy1, hy2⟩ := mem_radicalIn_iff.1 hy
    exact mem_radicalIn_iff.2 ⟨add_mem hx1 hy1, Ideal.add_mem _ hx2 hy2⟩
  | smul a x _ hx =>
    obtain ⟨hx1, hx2⟩ := mem_radicalIn_iff.1 hx
    refine mem_radicalIn_iff.2 ⟨?_, ?_⟩
    · rw [Subalgebra.smul_def]; exact mul_mem a.2 hx1
    · have := Ideal.mul_mem_left _ a hx2
      convert this using 1
      apply Subtype.ext
      simp [Subalgebra.smul_def]

lemma spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have := Submodule.smul_mem _ (⟨(a : K), h a.2⟩ : R') hx
    convert this using 1
    simp [Subalgebra.smul_def]

lemma radicalIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : radicalIn R S ⊆ radicalIn R' S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_of_le h hn⟩

lemma subset_radicalIn {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : S ⊆ radicalIn R S :=
  fun f hf => ⟨h hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

lemma radicalIn_subset_of_subset {R : Subalgebra k K} {I J : Set K} (h : I ⊆ radicalIn R J) : radicalIn R I ⊆ radicalIn R J := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨_, m, hm⟩ := spanIn_subset_radicalIn h hn
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

lemma radicalIn_spanIn {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : radicalIn R (spanIn R S) = radicalIn R S :=
  Set.Subset.antisymm (radicalIn_subset_of_subset (spanIn_subset_radicalIn (subset_radicalIn h))) (radicalIn_mono Submodule.subset_span)

lemma spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} :
    spanIn R' (spanIn R S) = spanIn R' S := by
  apply Set.Subset.antisymm
  · have : spanIn R S ⊆ spanIn R' S := spanIn_subset_of_le h
    intro x hx
    have := Submodule.span_mono (R := R') this hx
    unfold spanIn at this ⊢
    rwa [Submodule.span_eq] at this
  · exact Submodule.span_mono Submodule.subset_span

def RadicalEquality.ofRadicalEq {R : Subalgebra k K} {π₁ π₂ : Set K} (C : LogCoordinates R π₁) (h : radicalIn R π₁ = radicalIn R π₂) :
    LogCoordinates R π₂ :=
  { C with bdry := C.bdry.imp fun _ ⟨ha, hb, hr⟩ => ⟨ha, hb, h.symm.trans hr⟩ }

theorem isMonomialIdeal_of_eq_spanIn {π J : IdealSheaf k K} {R : Subalgebra k K} {S : Set K} (hJ : J R = spanIn R S)
    (hS : S ⊆ monomials π R) : IsMonomialIdeal π J R := by
  have hSJ : S ⊆ J R := by rw [hJ]; exact Submodule.subset_span
  unfold IsMonomialIdeal
  apply Set.Subset.antisymm
  · intro f hf
    rw [hJ] at hf
    exact Submodule.span_mono (fun x hx => Set.mem_inter (hSJ hx) (hS hx)) hf
  · intro f hf
    rw [hJ]
    refine Submodule.span_le.2 (fun x hx => ?_) hf
    have := hx.1
    rw [hJ] at this
    exact this

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {g : K} (h : (1 : K) ∈ spanIn R {g}) (hg : g ∈ R) :
    IsUnitIn R g := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  simp only [Subalgebra.smul_def, smul_eq_mul] at ha
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at ha; exact zero_ne_one ha
  refine ⟨hg, hg0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha]; exact a.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure

end ComapSpan

section ResidueImageSet

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ξ : Subalgebra k K}
  {ρ : ξ →ₐ[k] K'}

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

theorem mem_residueImage_iff {R : Subalgebra k K} {x : K'} : x ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  unfold residueImage
  rw [Subalgebra.mem_map]
  rfl

theorem map_mem_residueImage {R : Subalgebra k K} (f : ξ) (hf : (f : K) ∈ R) : ρ f ∈ residueImage ρ R :=
  mem_residueImage_iff.2 ⟨f, hf, rfl⟩

theorem residueImageSet_spanIn_subset {R : Subalgebra k K} (hRξ : R ≤ ξ) {R' : Subalgebra k K'} (hR' : residueImage ρ R ≤ R')
    {S : Set K} (hS : S ⊆ R) : residueImageSet ρ (spanIn R S) ⊆ spanIn R' (residueImageSet ρ S) := by
  rintro z ⟨f, hf, rfl⟩
  have key : ∀ x, x ∈ Submodule.span R S → ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ Submodule.span R' (residueImageSet ρ S) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hRξ (hS hx), Submodule.subset_span ⟨⟨x, hRξ (hS hx)⟩, hx, rfl⟩⟩
    | zero => exact ⟨ξ.zero_mem, by
        have : (⟨0, ξ.zero_mem⟩ : ξ) = 0 := rfl
        rw [this, map_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨ξ.add_mem hx1 hy1, ?_⟩
      have : (⟨x + y, ξ.add_mem hx1 hy1⟩ : ξ) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
      rw [this, map_add]; exact add_mem hx2 hy2
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      have ha : (a : K) ∈ ξ := hRξ a.2
      have hm : a • x ∈ ξ := by rw [Subalgebra.smul_def]; exact ξ.mul_mem ha hx1
      refine ⟨hm, ?_⟩
      have : (⟨a • x, hm⟩ : ξ) = ⟨(a : K), ha⟩ * ⟨x, hx1⟩ := Subtype.ext (by simp [Subalgebra.smul_def])
      rw [this, map_mul]
      have h2 := Submodule.smul_mem _ (⟨ρ ⟨(a : K), ha⟩, hR' (map_mem_residueImage _ a.2)⟩ : R') hx2
      convert h2 using 1
      rw [Subalgebra.smul_def, smul_eq_mul]
  obtain ⟨h, hm⟩ := key f hf
  exact hm

theorem spanIn_residueImageSet_spanIn {R : Subalgebra k K} (hRξ : R ≤ ξ) {R' : Subalgebra k K'} (hR' : residueImage ρ R ≤ R')
    {S : Set K} (hS : S ⊆ R) : spanIn R' (residueImageSet ρ (spanIn R S)) = spanIn R' (residueImageSet ρ S) := by
  apply Set.Subset.antisymm
  · exact Submodule.span_le.2 (residueImageSet_spanIn_subset hRξ hR' hS)
  · refine Submodule.span_mono ?_
    rintro z ⟨f, hf, rfl⟩
    exact ⟨f, Submodule.subset_span hf, rfl⟩

theorem residueImageSet_singleton {g : K} (hg : g ∈ ξ) : residueImageSet ρ {g} = {ρ ⟨g, hg⟩} := by
  ext z
  constructor
  · rintro ⟨f, hf, rfl⟩
    have : f = ⟨g, hg⟩ := Subtype.ext hf
    rw [this]; rfl
  · rintro rfl
    exact ⟨⟨g, hg⟩, rfl, rfl⟩

theorem exists_lift_of_mem_spanIn_residueImage {R : Subalgebra k K} {T' : Set K'} {L : Set K}
    (hT : ∀ z ∈ T', ∃ m : ξ, (m : K) ∈ L ∧ ρ m = z) :
    ∀ z ∈ spanIn (residueImage ρ R) T', ∃ g : ξ, (g : K) ∈ spanIn R L ∧ ρ g = z := by
  intro z hz
  change z ∈ Submodule.span (residueImage ρ R) T' at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, hm, rfl⟩ := hT z hz
    exact ⟨m, Submodule.subset_span hm, rfl⟩
  | zero => exact ⟨0, by simp only [ZeroMemClass.coe_zero]; exact zero_mem (Submodule.span R L), map_zero ρ⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, hg1, rfl⟩ := hx
    obtain ⟨g2, hg2, rfl⟩ := hy
    exact ⟨g1 + g2, by simp only [AddMemClass.coe_add]; exact add_mem hg1 hg2, map_add ρ g1 g2⟩
  | smul a x _ hx =>
    obtain ⟨g1, hg1, rfl⟩ := hx
    obtain ⟨t, htR, hta⟩ := mem_residueImage_iff.1 a.2
    refine ⟨t * g1, ?_, ?_⟩
    · have := Submodule.smul_mem (Submodule.span R L) (⟨(t : K), htR⟩ : R) hg1
      simp only [Subalgebra.smul_def] at this
      exact this
    · rw [map_mul, hta, Subalgebra.smul_def, smul_eq_mul]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure

end ResidueImageSet

section MonomialIdealPreimage

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ξ : Subalgebra k K}
  {ρ : ξ →ₐ[k] K'}

theorem isMonomialIdeal_preimage_of_residueMap (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K} {π : IdealSheaf k K} {π' J' : IdealSheaf k K'} {R : Subalgebra k K}
    (hRξ : R ≤ ξ) (hiff : ∀ R'', (R'' ∈ restrictSpace X ρ ∧ LiesOverInClosure X ρ R'' R) ↔ R'' = residueImage ρ R)
    (hJs : spanIn (residueImage ρ R) (J' (residueImage ρ R)) = J' (residueImage ρ R)) (hJm : IsMonomialIdeal π' J' (residueImage ρ R))
    (hlift : ∀ m' ∈ monomials π' (residueImage ρ R), ∃ m : ξ, (m : K) ∈ R ∧ (m : K) ≠ 0 ∧ π R ⊆ radicalIn R {(m : K)} ∧ ρ m = m')
    {S0 : Set K} (hcl : closureIdeal ξ R = spanIn R S0) (hS0 : S0 ⊆ monomials π R) :
    IsMonomialIdeal π (preimageIdeal X ρ J') R := by
  set R' := residueImage ρ R with hR'
  have hmem : ∀ f, f ∈ preimageIdeal X ρ J' R ↔ f ∈ R ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ J' R' := by
    intro f
    constructor
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun h => hf h R' ((hiff R').2 rfl).1 ((hiff R').2 rfl).2⟩
    · rintro ⟨hfR, hf⟩
      refine ⟨hfR, fun h R'' hR'' hb => ?_⟩
      rw [(hiff R'').1 ⟨hR'', hb⟩]
      exact hf h
  set L : Set K := {m | m ∈ monomials π R ∧ ∀ h : m ∈ ξ, ρ ⟨m, h⟩ ∈ J' R'} with hL
  have hLR : L ⊆ R := fun m hm => hm.1.1
  have hS0R : S0 ⊆ R := fun m hm => (hS0 hm).1
  have hJsub : ∀ z, z ∈ Submodule.span R' (J' R') → z ∈ J' R' := fun z hz => by
    rw [← hJs]; exact hz
  have hcl0 : ∀ f ∈ closureIdeal ξ R, f ∈ preimageIdeal X ρ J' R := by
    intro f hf
    refine (hmem f).2 ⟨hf.1, fun h => ?_⟩
    have hn : ¬ IsUnitIn ξ f := (hf.2 hRξ).2
    have : ρ ⟨f, h⟩ = 0 := (hρ.2 ⟨f, h⟩).2 hn
    rw [this]
    exact hJsub 0 (zero_mem _)
  have hspan : spanIn R (S0 ∪ L) ⊆ preimageIdeal X ρ J' R := by
    intro x hx
    change x ∈ Submodule.span R (S0 ∪ L) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact hcl0 x (by rw [hcl]; exact Submodule.subset_span hx)
      · exact (hmem x).2 ⟨hLR hx, hx.2⟩
    | zero => exact hcl0 0 ⟨R.zero_mem, fun _ => ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := (hmem x).1 hx
      obtain ⟨hy1, hy2⟩ := (hmem y).1 hy
      refine (hmem _).2 ⟨R.add_mem hx1 hy1, fun h => ?_⟩
      have : (⟨x + y, h⟩ : ξ) = ⟨x, hRξ hx1⟩ + ⟨y, hRξ hy1⟩ := rfl
      rw [this, map_add]
      exact hJsub _ (add_mem (Submodule.subset_span (hx2 _)) (Submodule.subset_span (hy2 _)))
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := (hmem x).1 hx
      have hax : a • x ∈ R := by rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx1
      refine (hmem _).2 ⟨hax, fun h => ?_⟩
      have : (⟨a • x, h⟩ : ξ) = ⟨(a : K), hRξ a.2⟩ * ⟨x, hRξ hx1⟩ :=
        Subtype.ext (by simp [Subalgebra.smul_def])
      rw [this, map_mul]
      have h2 := Submodule.smul_mem (Submodule.span R' (J' R'))
        (⟨ρ ⟨(a : K), hRξ a.2⟩, map_mem_residueImage _ a.2⟩ : R') (Submodule.subset_span (hx2 (hRξ hx1)))
      rw [Subalgebra.smul_def, smul_eq_mul] at h2
      exact hJsub _ h2
  have heq : preimageIdeal X ρ J' R = spanIn R (S0 ∪ L) := by
    apply Set.Subset.antisymm _ hspan
    intro f hf
    obtain ⟨hfR, hf'⟩ := (hmem f).1 hf
    have hz : ρ ⟨f, hRξ hfR⟩ ∈ spanIn R' (J' R' ∩ monomials π' R') := by
      have := hf' (hRξ hfR)
      rw [hJm] at this
      exact this
    obtain ⟨g, hg, hgf⟩ := exists_lift_of_mem_spanIn_residueImage (R := R) (L := L) (fun z hz => by
      obtain ⟨m, hmR, hm0, hmπ, rfl⟩ := hlift z hz.2
      refine ⟨m, ⟨⟨hmR, hm0, hmπ⟩, fun h => ?_⟩, rfl⟩
      have : (⟨(m : K), h⟩ : ξ) = m := rfl
      rw [this]; exact hz.1) _ hz
    have hgR : (g : K) ∈ R := spanIn_subset hLR hg
    have hd : f - g ∈ closureIdeal ξ R := by
      refine ⟨R.sub_mem hfR hgR, fun _ => ⟨ξ.sub_mem (hRξ hfR) g.2, fun hu => ?_⟩⟩
      have h0 : ρ (⟨f, hRξ hfR⟩ - g) = 0 := by rw [map_sub, hgf, sub_self]
      exact (hρ.2 _).1 h0 hu
    rw [hcl] at hd
    have : f = (f - g) + g := by ring
    rw [this]
    exact add_mem (Submodule.span_mono Set.subset_union_left hd)
      (Submodule.span_mono Set.subset_union_right hg)
  exact isMonomialIdeal_of_eq_spanIn heq (Set.union_subset hS0 fun m hm => hm.1)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure

end MonomialIdealPreimage

section SpanOfNonunitCoordinates

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_nonUnit_coordinates {R ξ : Subalgebra k K} (hRξ : R ≤ ξ) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ R)
    {x : K} (a : Fin r → ℕ) (hu : IsUnitIn R (x / ∏ l, (e l : K) ^ a l)) (hx : x ∈ nonUnitsIn ξ) :
    x ∈ spanIn ξ (nonUnitsIn ξ ∩ Set.range fun i => (e i : K)) := by
  classical
  set P := ∏ l, (e l : K) ^ a l with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Units.ne_zero _)
  have hxP : x = x / P * P := (div_mul_cancel₀ x hP0).symm
  by_cases hex : ∃ l, 0 < a l ∧ (e l : K) ∈ nonUnitsIn ξ
  · obtain ⟨l, hl, hlN⟩ := hex
    set t := x / P * ((e l : K) ^ (a l - 1) * ∏ j ∈ Finset.univ.erase l, (e j : K) ^ a j) with ht
    have htR : t ∈ R := R.mul_mem hu.1 (R.mul_mem (R.pow_mem (he l) _)
      (prod_mem fun j _ => R.pow_mem (he j) _))
    have hxt : x = t * (e l : K) := by
      have h1 : P = (e l : K) ^ (a l - 1) * (e l : K) * ∏ j ∈ Finset.univ.erase l, (e j : K) ^ a j := by
        rw [hP, ← Finset.mul_prod_erase Finset.univ (fun j => (e j : K) ^ a j) (Finset.mem_univ l),
          pow_sub_one_mul (Nat.pos_iff_ne_zero.1 hl)]
      rw [ht, mul_assoc, show ((e l : K) ^ (a l - 1) * ∏ j ∈ Finset.univ.erase l, (e j : K) ^ a j) * (e l : K) = P by
        rw [h1]; ring, div_mul_cancel₀ x hP0]
    rw [hxt]
    have hmem : (e l : K) ∈ nonUnitsIn ξ ∩ Set.range fun i => (e i : K) := ⟨hlN, l, rfl⟩
    refine Submodule.span_mono (Set.singleton_subset_iff.2 hmem) ?_
    show t * (e l : K) ∈ Submodule.span ξ {(e l : K)}
    exact Submodule.mem_span_singleton.2 ⟨⟨t, hRξ htR⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · exfalso
    simp only [not_exists, not_and] at hex
    have hPU : IsUnitIn ξ P := by
      refine isUnitIn_prod _ _ fun l _ => ?_
      by_cases hl : a l = 0
      · rw [hl, pow_zero]; exact isUnitIn_one ξ
      · have hlU : IsUnitIn ξ (e l : K) := by
          by_contra hn
          exact hex l (Nat.pos_of_ne_zero hl) ⟨hRξ (he l), hn⟩
        exact isUnitIn_pow hlU _
    exact hx.2 (by rw [hxP]; exact isUnitIn_mul (isUnitIn_of_le hRξ hu) hPU)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure

end SpanOfNonunitCoordinates

section LogCoordinatesOfSnc

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

universe u

theorem eq_zero_and_exists_logCoordinates_isSimpleNormalCrossings {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hRegularParameterProperties : RegularParameterProperties k)
    (hCB : TransverseCutProperties k) (hTS : SncOfTraceOnStratum k) {A : LocalizedFrame k} {ξ : Subalgebra k A.K} {r c : ℕ} {E : Fin r → IdealSheaf k A.K}
    {φ σ : IdealSheaf k A.K} {K' : Type u} [Field K'] [Algebra k K'] {ρ : ξ →ₐ[k] K'} (hS : StratumHypotheses A ξ r c E φ σ)
    (hρ : IsResidueMap ξ ρ) {R : Subalgebra k A.K} (hR : R ∈ A.space) (hRξ : R ≤ ξ) (h1 : (1 : A.K) ∉ σ R) :
    c = 0 ∧ ∃ (C : LogCoordinates R (A.F.π R)) (φ0 : ξ), IsSimpleNormalCrossings C ∧ φ R = spanIn R {(φ0 : A.K)} ∧
      (∀ i, (C.e i : A.K) ∈ monomials A.F.π R) ∧ (∀ i, ∃ x ∈ monomials A.F.π R, E i R = spanIn R {x}) ∧
      closureIdeal ξ R = spanIn R (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : A.K)) ∧ IsNormal (residueImage ρ R) ∧
      (∃ C' : LogCoordinates (residueImage ρ R) {ρ φ0}, IsSimpleNormalCrossings C') ∧
      ∀ m' ∈ monomials (fun _ => {ρ φ0}) (residueImage ρ R), ∃ m : ξ, (m : A.K) ∈ R ∧ (m : A.K) ≠ 0 ∧
        A.F.π R ⊆ radicalIn R {(m : A.K)} ∧ ρ m = m' := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨⟨C, hsnc⟩, hc⟩ := hS.snc R hR h1
  have essOf : ∀ {R₁ : Subalgebra k A.K}, R₁ ∈ A.space → IsEssentiallyFiniteType R₁ := fun hR₁ => by
    obtain ⟨affineChart, hA0, hRA0, -⟩ := hV.pt hX hR₁
    exact ⟨affineChart, hA0.1, hA0.2.1, hRA0⟩
  have hess := essOf hR
  have hξR : ξ ∈ spec R := (hV.gen hX hR).2 ⟨hS.mem, hRξ⟩
  have hπR : A.F.π R ⊆ R := subset_of_isCoherentIdeal hV hI hX A.F.idl hR
  have hpull : ∀ {R₁ : Subalgebra k A.K}, R₁ ∈ A.space → pullback A.space A.F.π R₁ = A.F.π R₁ :=
    fun hR₁ => hI.pull_self hX A.F.idl hR₁
  obtain ⟨g, hg⟩ := hS.phi.2 R hR
  have hφI : IsCoherentIdeal A.space φ := hS.phi.1.1.1
  have hgR : g ∈ R := subset_of_isCoherentIdeal hV hI hX hφI hR (by rw [hg]; exact Submodule.subset_span rfl)
  have hφξ : φ ξ = spanIn ξ {g} := by rw [hI.gen hX hφI hR hS.mem hRξ, hg, spanIn_spanIn_of_le hRξ]
  have hgU : IsUnitIn ξ g := isUnitIn_of_one_mem_spanIn (hφξ ▸ hS.unit) (hRξ hgR)
  have hπg : A.F.π R ⊆ radicalIn R {g} := by
    intro f hf
    have := hS.phi.1.1.2.2 R hR (by rw [hpull hR]; exact hf)
    rw [hg, radicalIn_spanIn (Set.singleton_subset_iff.2 hgR)] at this
    exact this
  obtain ⟨heN, -, -, -, hrad⟩ := hRegularParameterProperties.mem C hess hsnc
  have heR : ∀ i, (C.e i : A.K) ∈ R := fun i => (heN i).1
  have heM : ∀ i, (C.e i : A.K) ∈ monomials A.F.π R := by
    intro i
    refine ⟨heR i, Units.ne_zero _, fun f hf => ?_⟩
    have h1' : f ∈ radicalIn R {∏ i, (C.e i : A.K)} := by rw [← hrad]; exact subset_radicalIn hπR hf
    refine radicalIn_subset_of_subset (fun y hy => ?_) h1'
    rw [Set.mem_singleton_iff.1 hy]
    refine ⟨prod_mem fun j _ => heR j, 1, ?_⟩
    rw [pow_one, ← Finset.mul_prod_erase Finset.univ (fun j => (C.e j : A.K)) (Finset.mem_univ i)]
    show (C.e i : A.K) * ∏ j ∈ Finset.univ.erase i, (C.e j : A.K) ∈ Submodule.span R {(C.e i : A.K)}
    exact Submodule.mem_span_singleton.2 ⟨⟨∏ j ∈ Finset.univ.erase i, (C.e j : A.K), prod_mem fun j _ => heR j⟩,
      by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  have hxE : ∀ i, ∃ x ∈ monomials A.F.π R, E i R = spanIn R {x} := by
    intro i
    obtain ⟨x, hx⟩ := (hS.E_st i).2 R hR
    have hEI : IsCoherentIdeal A.space (E i) := (hS.E_st i).1.1.1
    have hxR : x ∈ R := subset_of_isCoherentIdeal hV hI hX hEI hR (by rw [hx]; exact Submodule.subset_span rfl)
    refine ⟨x, ⟨hxR, ?_, ?_⟩, hx⟩
    · rintro rfl
      obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (isOpenIn_self hV hX) hEI hR
      have hf : f ∈ E i R := by rw [hT]; exact Submodule.subset_span hfT
      rw [hx] at hf
      have hf' : f ∈ Submodule.span R {(0 : A.K)} := hf
      rw [Submodule.span_zero_singleton, Submodule.mem_bot] at hf'
      exact hf0 hf'
    · intro f hf
      have := (hS.E_st i).1.1.2.2 R hR (by rw [hpull hR]; exact hf)
      rw [hx, radicalIn_spanIn (Set.singleton_subset_iff.2 hxR)] at this
      exact this
  choose x hxM hxE' using hxE
  have hξloc : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξR).1
  obtain ⟨Cξ, b, hr, hsξ, hclξ, hEξ⟩ := hS.cut ξ hS.mem le_rfl hS.unit
  have hEξ' : ∀ i, E i ξ = spanIn ξ {x i} := fun i => by
    rw [hI.gen hX (hS.E_st i).1.1.1 hR hS.mem hRξ, hxE' i, spanIn_spanIn_of_le hRξ]
  have hxN : ∀ i, x i ∈ nonUnitsIn ξ := by
    intro i
    have h1 : x i ∈ E i ξ := by rw [hEξ' i]; exact Submodule.subset_span rfl
    rw [hEξ i] at h1
    have heξ := (hRegularParameterProperties.mem Cξ (essOf hS.mem) hsξ).1 (Fin.cast hr i)
    rw [← hB.nonU_add hξloc]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 heξ) h1
  have hxS : ∀ i, x i ∈ spanIn ξ (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : A.K)) := by
    intro i
    obtain ⟨a, ha⟩ := hRegularParameterProperties.mono C hess hsnc (x i) (hxM i).1 (hxM i).2.1 (hxM i).2.2
    exact mem_spanIn_nonUnit_coordinates hRξ C.e heR a ha (hxN i)
  have hclξξ : closureIdeal ξ ξ = nonUnitsIn ξ := by
    ext f
    simp only [closureIdeal, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
  have hN : nonUnitsIn ξ = spanIn ξ (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : A.K)) := by
    apply Set.Subset.antisymm
    · intro f hf
      rw [← hclξξ, hclξ] at hf
      have hyb : Set.range (fun l => Cξ.y (b l)) = ∅ := Set.range_eq_empty_iff.2 (by rw [hc]; infer_instance)
      rw [hyb, Set.union_empty] at hf
      refine Submodule.span_le.2 (fun y hy => ?_) hf
      obtain ⟨j, rfl⟩ := hy
      have hj : (Cξ.e j : A.K) ∈ E (Fin.cast hr.symm j) ξ := by
        rw [hEξ (Fin.cast hr.symm j)]
        have hjj : Fin.cast hr (Fin.cast hr.symm j) = j := Fin.ext rfl
        rw [hjj]
        exact Submodule.subset_span rfl
      rw [hEξ'] at hj
      exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (hxS _)) hj
    · intro f hf
      rw [← hB.nonU_add hξloc]
      exact Submodule.span_mono Set.inter_subset_left hf
  have hcond : ∀ i, IsUnitIn ξ (C.e i : A.K) → ∀ ξ' ∈ spec R, ξ' ≤ ξ → ¬ IsUnitIn ξ' (C.e i : A.K) →
      ¬ IsUnitIn ξ' (((⟨g, hRξ hgR⟩ : ξ)) : A.K) := by
    intro i hiU ξ' hξ' hξ'ξ hni hgu
    obtain ⟨hξ'X, hRξ'⟩ := (hV.gen hX hR).1 hξ'
    have hφ' : (1 : A.K) ∈ φ ξ' := by
      rw [hI.gen hX hφI hR hξ'X hRξ', hg, spanIn_spanIn_of_le hRξ']
      show (1 : A.K) ∈ Submodule.span ξ' {g}
      exact Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hgu.2.2⟩, by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact inv_mul_cancel₀ hgu.2.1⟩
    have hcut' := isCutOutByBoundary_of_transverseCutWithBoundaryIdeals (hS.cut ξ' hξ'X hξ'ξ hφ')
    have hξsp : ξ ∈ spec ξ' := (hV.gen hX hξ'X).2 ⟨hS.mem, hξ'ξ⟩
    have hM := (hCB A.F.π ξ ξ' ρ r c (essOf hξ'X) hξsp hρ hcut').2.2.2.2.1
    have hπξ' : A.F.π ξ' ⊆ ξ' := subset_of_isCoherentIdeal hV hI hX A.F.idl hξ'X
    have heM' : (C.e i : A.K) ∈ monomials A.F.π ξ' := by
      refine ⟨hRξ' (heR i), Units.ne_zero _, ?_⟩
      rw [hI.gen hX A.F.idl hR hξ'X hRξ']
      exact spanIn_subset_radicalIn (fun f hf => radicalIn_subset_of_le hRξ' ((heM i).2.2 hf))
    have h2 := hM _ heM' 1 (one_mem_monomials hπξ') (by rw [div_one]; exact hiU)
    rw [div_one] at h2
    exact hni h2
  obtain ⟨hT1, hT2, hT3, hT4⟩ :=
    hTS ξ R ρ (A.F.π R) C ⟨g, hRξ hgR⟩ hess hξR hρ hsnc hN hgR hgU hπg hcond
  exact ⟨hc, C, ⟨g, hRξ hgR⟩, hsnc, hg, heM, fun i => ⟨x i, hxM i, hxE' i⟩, hT1, hT2, hT3, hT4⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure

end LogCoordinatesOfSnc

section GoodSignature

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
universe u

theorem goodSignature_of_transverseCutProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hRegularParameterProperties : RegularParameterProperties k) (hCB : TransverseCutProperties k) (hTS : SncOfTraceOnStratum k) (hRB : ClosureNormalizationProperties k) : RestrictionLogRegularNearNbhd k := by
  intro A ξ r c E φ σ K' _ _ F' c' ρ hS hres
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hρ : IsResidueMap ξ ρ := hres.res
  have hRB' := hRB A.space ξ ρ hX hS.mem hρ
  have hresI : ∀ J R' R, IsLocalSubalgebra R' → LiesOverInClosure A.space ρ R' R → restrictIdeal A.space ρ J R' = spanIn R' (residueImageSet ρ (J R)) :=
    hRB'.2.2.2.2.1
  have hlocX : ∀ R' ∈ F'.X, IsLocalSubalgebra R' ∧ ∃ R, LiesOverInClosure A.space ρ R' R := by
    intro R' hR'
    rw [hres.X_eq] at hR'
    obtain ⟨R, hb, hsp⟩ := hR'
    exact ⟨(hB.spec_iff.1 hsp).1, R, hb⟩
  have hprinc : ∀ (J : IdealSheaf k A.K) R' R, IsLocalSubalgebra R' → LiesOverInClosure A.space ρ R' R → IsCoherentIdeal A.space J → ∀ g, J R = spanIn R {g} →
      ∃ hg : g ∈ ξ, restrictIdeal A.space ρ J R' = spanIn R' {ρ ⟨g, hg⟩} := by
    intro J R' R hloc hb hJ g hg
    have hgR : g ∈ R := subset_of_isCoherentIdeal hV hI hX hJ hb.1 (by rw [hg]; exact Submodule.subset_span rfl)
    refine ⟨hb.2.1 hgR, ?_⟩
    rw [hresI J R' R hloc hb, hg, spanIn_residueImageSet_spanIn hb.2.1 hb.2.2.1 (Set.singleton_subset_iff.2 hgR),
      residueImageSet_singleton (hb.2.1 hgR)]
  refine ⟨fun R' hR' => ?_, fun R hR hRξ h1 => ?_⟩
  · obtain ⟨hloc, R, hb⟩ := hlocX R' hR'
    obtain ⟨gσ, hgσ⟩ := hS.sig.2 R hb.1
    obtain ⟨hgξ, hσ'⟩ := hprinc σ R' R hloc hb hS.sig.1.1.1 gσ hgσ
    refine ⟨⟨_, hσ'⟩, fun h1 => ?_⟩
    have h1R : (1 : A.K) ∉ σ R := by
      intro h
      apply h1
      rw [hresI σ R' R hloc hb]
      exact Submodule.subset_span ⟨1, h, map_one ρ⟩
    obtain ⟨hc, C, φ0, hsnc, hφg, -, -, -, hnorm, ⟨C', hC'⟩, -⟩ :=
      eq_zero_and_exists_logCoordinates_isSimpleNormalCrossings hB hV hI hRegularParameterProperties hCB hTS hS hρ hb.1 hb.2.1 h1R
    have hR'eq : R' = residueImage ρ R :=
      ((hRB'.2.2.1 R hb.1 hb.2.1).2.2.2.1 hnorm R').1 ⟨by rw [← hres.X_eq]; exact hR', hb⟩
    have hφ0R : (φ0 : A.K) ∈ R :=
      subset_of_isCoherentIdeal hV hI hX hS.phi.1.1.1 hb.1 (by rw [hφg]; exact Submodule.subset_span rfl)
    obtain ⟨hg0, hπ'⟩ := hprinc φ R' R hloc hb hS.phi.1.1.1 φ0 hφg
    rw [← hres.π_eq R' hR'] at hπ'
    subst hR'eq
    refine ⟨⟨ResolutionNearStratumClosure.RadicalEquality.ofRadicalEq C' ?_⟩, hc⟩
    rw [hπ', radicalIn_spanIn (Set.singleton_subset_iff.2 (map_mem_residueImage φ0 hφ0R))]
  · obtain ⟨hc, C, φ0, hsnc, hφg, heM, hxE, hcl, hnorm, ⟨C', hC'⟩, hlift⟩ :=
      eq_zero_and_exists_logCoordinates_isSimpleNormalCrossings hB hV hI hRegularParameterProperties hCB hTS hS hρ hR hRξ h1
    have hRR := hRB'.2.2.1 R hR hRξ
    have hloc' : IsLocalSubalgebra (residueImage ρ R) := hRR.1
    have hiff := hRR.2.2.2.1 hnorm
    have hbel : LiesOverInClosure A.space ρ (residueImage ρ R) R := ⟨hR, hRξ, le_rfl, subset_rfl⟩
    have hmemX : residueImage ρ R ∈ F'.X := by rw [hres.X_eq]; exact ((hiff _).2 rfl).1
    have hφ0R : (φ0 : A.K) ∈ R :=
      subset_of_isCoherentIdeal hV hI hX hS.phi.1.1.1 hR (by rw [hφg]; exact Submodule.subset_span rfl)
    have hπ' : F'.π (residueImage ρ R) = spanIn (residueImage ρ R) {ρ φ0} := by
      obtain ⟨hg0, h⟩ := hprinc φ (residueImage ρ R) R hloc' hbel hS.phi.1.1.1 φ0 hφg
      rw [hres.π_eq _ hmemX, h]
    have hS0 : (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : A.K)) ⊆ monomials A.F.π R := by
      rintro y ⟨-, i, rfl⟩
      exact heM i
    refine ⟨hmemX, isMonomialIdeal_of_eq_spanIn hcl hS0, ?_, ?_, ?_⟩
    · choose x hxM hxE' using hxE
      refine isMonomialIdeal_of_eq_spanIn (S := Set.range x) ?_ (by rintro _ ⟨i, rfl⟩; exact hxM i)
      show spanIn R (⋃ i, E i R) = spanIn R (Set.range x)
      simp only [hxE', spanIn, Submodule.span_iUnion, Submodule.span_eq, ← Set.iUnion_singleton_eq_range]
    · intro hle
      rw [hres.π_eq _ hmemX, hresI σ _ R hloc' hbel, hresI φ _ R hloc' hbel]
      exact Submodule.span_mono (fun z ⟨f, hf, hfz⟩ => ⟨f, hle hf, hfz⟩)
    · intro J' hJ' hJm
      refine isMonomialIdeal_preimage_of_residueMap hρ hRξ hiff (spanIn_eq_self_of_isCoherentIdeal hV hI F'.var hJ' hmemX) hJm ?_ hcl hS0
      intro m' hm'
      exact hlift m' ⟨hm'.1, hm'.2.1, fun z hz => hm'.2.2 (by rw [hπ']; exact Submodule.subset_span hz)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end GoodSignature
