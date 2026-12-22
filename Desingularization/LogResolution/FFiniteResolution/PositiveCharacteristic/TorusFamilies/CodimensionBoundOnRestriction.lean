module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadiusUnit
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.KernelVectorUnits

@[expose] public section

section MonomialSubmonoid

section ResidueImageLocalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem spanIn_subset_spanIn {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) :
    spanIn R T ⊆ spanIn S T := by
  intro x hx
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact (Submodule.span S T).smul_mem (⟨r, h r.2⟩ : S) a

theorem mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {c y : K} (hc : c ∈ R)
    (hy : y ∈ spanIn R T) : c * y ∈ spanIn R T :=
  (Submodule.span R T).smul_mem (⟨c, hc⟩ : R) hy

theorem mem_spanIn_singleton_iff {S : Subalgebra k K} {n f : K} :
    f ∈ spanIn S {n} ↔ ∃ a ∈ S, f = a * n := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem spanIn_subset_radicalIn {S S' : Subalgebra k K} (hle : S ≤ S') {n : K} {I : Set K}
    (hI : I ⊆ radicalIn S {n}) (hn : n ∈ S) : spanIn S' I ⊆ radicalIn S' {n} := by
  classical
  let n' : S' := ⟨n, hle hn⟩
  let J : Ideal S' := (Ideal.span {n'}).radical
  have key : ∀ f : S', f ∈ J ↔ (f : K) ∈ radicalIn S' {n} := by
    intro f
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨f.2, m, mem_spanIn_singleton_iff.2 ⟨a, a.2, ?_⟩⟩
      have := congrArg (fun x : S' => (x : K)) ha
      simpa [n'] using this.symm
    · rintro ⟨_, m, hm⟩
      obtain ⟨a, ha, he⟩ := mem_spanIn_singleton_iff.1 hm
      refine ⟨m, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, Subtype.ext ?_⟩⟩
      simp [n', he]
  intro f hf
  simp only [spanIn, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxS, m, hm⟩ := hI hx
    obtain ⟨a, ha, he⟩ := mem_spanIn_singleton_iff.1 hm
    exact ⟨hle hxS, m, mem_spanIn_singleton_iff.2 ⟨a, hle ha, he⟩⟩
  | zero => exact ⟨S'.zero_mem, 1, mem_spanIn_singleton_iff.2 ⟨0, S'.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy =>
    have := J.add_mem ((key ⟨x, hx.1⟩).2 hx) ((key ⟨y, hy.1⟩).2 hy)
    simpa using (key _).1 this
  | smul a x _ hx =>
    have := J.mul_mem_left a ((key ⟨x, hx.1⟩).2 hx)
    simpa [Subalgebra.smul_def] using (key _).1 this

theorem mem_monomials_of_mem_monomials_pullback {X : BirationalSpace k K} {π : IdealSheaf k K} (hπ : IsCoherentIdeal X π) {O z R₁ : Subalgebra k K}
    (hO : GlobalPresentations.IsAffineChart O) (hOX : spec O ⊆ X) (hz : z ∈ spec O) (hR₁ : R₁ ∈ spec O) (hle : z ≤ R₁)
    {n : K} (hn : n ∈ monomials (pullback X π) z) : n ∈ monomials π R₁ := by
  obtain ⟨S, -, -, -, hS⟩ := hπ O hO hOX
  refine ⟨hle hn.1, hn.2.1, ?_⟩
  rw [hS R₁ hR₁]
  refine spanIn_subset_radicalIn hle (fun s hs => hn.2.2 ?_) hn.1
  apply Submodule.subset_span
  refine ⟨z, hOX hz, ⟨le_refl _, subset_refl _⟩, ?_⟩
  rw [hS z hz]
  exact Submodule.subset_span hs

theorem exists_pow_mul_mem_of_forall_mem_localizationAt {z' : Subalgebra k K} (g : z') (y : K)
    (h : ∀ P : Ideal z', P.IsPrime → g ∉ P → y ∈ localizationAt z' P) :
    ∃ M : ℕ, (g : K) ^ M * y ∈ z' := by
  let I : Ideal z' :=
    { carrier := {s | (s : K) * y ∈ z'}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : z') : K) * y ∈ z'
        push_cast
        rw [add_mul]
        exact z'.add_mem ha hb
      zero_mem' := by
        show ((0 : z') : K) * y ∈ z'
        simp
      smul_mem' := fun c {s} hs => by
        show ((c * s : z') : K) * y ∈ z'
        push_cast
        rw [mul_assoc]
        exact z'.mul_mem c.2 hs }
  by_contra hno
  push_neg at hno
  have hg : g ∉ I.radical := by
    rintro ⟨M, hM⟩
    apply hno M
    have : ((g ^ M : z') : K) * y ∈ z' := hM
    simpa using this
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hg
  push_neg at hg
  obtain ⟨J, ⟨hIleJ, hJ⟩, hgJ⟩ := hg
  obtain ⟨a, b, hb, hy⟩ := (mem_localizationAt_iff hJ).1 (h J hJ hgJ)
  apply hb
  apply hIleJ
  show (b : K) * y ∈ z'
  rw [hy, mul_div_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  exact a.2

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K')

theorem mem_residueImage {R : Subalgebra k K} (hR : R ≤ ξ) {s : K} (hs : s ∈ R) :
    ρ ⟨s, hR hs⟩ ∈ residueImage ρ R :=
  ⟨⟨s, hR hs⟩, hs, rfl⟩

theorem exists_eq_of_mem_residueImage {R : Subalgebra k K} {y : K'} (hy : y ∈ residueImage ρ R) :
    ∃ s : ξ, (s : K) ∈ R ∧ ρ s = y := by
  obtain ⟨s, hs, rfl⟩ := hy
  exact ⟨s, hs, rfl⟩

theorem isUnitIn_residueImage (hres : IsResidueMap ξ ρ) {R : Subalgebra k K} (hR : R ≤ ξ) {s : K} (hs : IsUnitIn R s) :
    IsUnitIn (residueImage ρ R) (ρ ⟨s, hR hs.1⟩) := by
  have hsξ : IsUnitIn ξ s := ⟨hR hs.1, hs.2.1, hR hs.2.2⟩
  refine ⟨mem_residueImage ρ hR hs.1, fun h0 => ((hres.2 _).1 h0) hsξ, ?_⟩
  have e : (ρ ⟨s, hR hs.1⟩)⁻¹ = ρ ⟨s⁻¹, hR hs.2.2⟩ := by
    rw [inv_eq_of_mul_eq_one_right]
    rw [← map_mul, show (⟨s, hR hs.1⟩ * ⟨s⁻¹, hR hs.2.2⟩ : ξ) = 1 from
      Subtype.ext (mul_inv_cancel₀ hs.2.1), map_one]
  rw [e]
  exact mem_residueImage ρ hR hs.2.2

theorem mem_nonUnitsIn_residueImage (hres : IsResidueMap ξ ρ) {R : Subalgebra k K} (hR : R ≤ ξ) (hloc : IsLocalSubalgebra R) {s : K}
    (hs : s ∈ nonUnitsIn R) : ρ ⟨s, hR hs.1⟩ ∈ nonUnitsIn (residueImage ρ R) := by
  refine ⟨mem_residueImage ρ hR hs.1, fun hu => hs.2 ?_⟩
  obtain ⟨h, hhR, hh⟩ := exists_eq_of_mem_residueImage ρ hu.2.2
  have h1 : ρ (⟨s, hR hs.1⟩ * h) = 1 := by rw [map_mul, hh, mul_inv_cancel₀ hu.2.1]
  have hsh : s * (h : K) ∈ R := R.mul_mem hs.1 hhR
  have hnot : ¬ IsUnitIn ξ (s * (h : K) - 1) := by
    have := (hres.2 (⟨s, hR hs.1⟩ * h - 1)).1 (by rw [map_sub, h1, map_one, sub_self])
    simpa using this
  rcases hloc (s * h) hsh with hu1 | hu1
  · refine ⟨hs.1, fun h0 => hu1.2.1 (by rw [h0, zero_mul]), ?_⟩
    have : s⁻¹ = h * (s * h)⁻¹ := by
      have hs0 : s ≠ 0 := fun h0 => hu1.2.1 (by rw [h0, zero_mul])
      have hh0 : (h : K) ≠ 0 := fun h0 => hu1.2.1 (by rw [h0, mul_zero])
      field_simp
    rw [this]
    exact R.mul_mem hhR hu1.2.2
  · exfalso
    apply hnot
    have hu2 : IsUnitIn ξ (1 - s * h) := ⟨hR hu1.1, hu1.2.1, hR hu1.2.2⟩
    refine ⟨ξ.sub_mem (ξ.mul_mem (hR hs.1) h.2) ξ.one_mem,
      fun h0 => hu2.2.1 (by rw [← neg_sub, h0, neg_zero]), ?_⟩
    rw [← neg_sub, inv_neg]
    exact ξ.neg_mem hu2.2.2

theorem isUnitIn_of_dominates (hres : IsResidueMap ξ ρ) {R : Subalgebra k K} (hR : R ≤ ξ) (hloc : IsLocalSubalgebra R)
    {R' : Subalgebra k K'} (hdom : Dominates R' (residueImage ρ R)) {s : K} (hs : s ∈ R)
    (hu : IsUnitIn R' (ρ ⟨s, hR hs⟩)) : IsUnitIn R s := by
  by_contra hn
  exact (hdom.2 (mem_nonUnitsIn_residueImage ρ hres hR hloc ⟨hs, hn⟩)).2 hu

theorem le_of_dominates_residueImage (hres : IsResidueMap ξ ρ) {O z R₁ : Subalgebra k K} {z' R₁' : Subalgebra k K'}
    (hzO : IsLocalizationOf O z) (hOR : O ≤ R₁) (hR₁ξ : R₁ ≤ ξ) (hR₁loc : IsLocalSubalgebra R₁) (hzξ : z ≤ ξ)
    (hz'z : residueImage ρ z ≤ z') (hz'R : z' ≤ R₁') (hdom : Dominates R₁' (residueImage ρ R₁)) : z ≤ R₁ := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hzO.2 x hx
  have hbR : IsUnitIn R₁ b := by
    apply isUnitIn_of_dominates ρ hres hR₁ξ hR₁loc hdom (hOR hb)
    have h1 := isUnitIn_residueImage ρ hres hzξ hbu
    exact ⟨hz'R (hz'z h1.1), h1.2.1, hz'R (hz'z h1.2.2)⟩
  rw [div_eq_mul_inv]
  exact R₁.mul_mem (hOR ha) hbR.2.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end ResidueImageLocalization

section CoherentIdealPullback

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ a b => exact R.add_mem a b
  | smul r x _ a => exact R.mul_mem r.2 a

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    IsLocalSubalgebra R := by
  obtain ⟨O, -, hRO, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.mp hRO).1

theorem isEssentiallyFiniteType_of_mem (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsEssentiallyFiniteType R := by
  obtain ⟨O, hO, hRO, -⟩ := hV.pt hX hR
  exact ⟨O, hO.1, hO.2.1, hRO⟩

theorem isCoherentIdeal_apply_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSO, -, hS⟩ := hJ O hO hOX
  rw [hS R hRO]
  exact spanIn_subset (hSO.trans (hB.spec_iff.mp hRO).2.1)

theorem one_mem_of_isUnitIn_mem (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) {f : K} (hf : f ∈ J R) (hu : IsUnitIn R f) : (1 : K) ∈ J R := by
  obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hX hR
  obtain ⟨S, -, -, -, hS⟩ := hJ O hO hOX
  rw [hS R hRO] at hf ⊢
  have := mul_mem_spanIn hu.2.2 hf
  rwa [inv_mul_cancel₀ hu.2.1] at this

theorem mem_monomials_pullback_of_mem_radicalIn (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {z : Subalgebra k K} (hz : z ∈ X)
    (hloc : IsLocalSubalgebra z) {g m : K} (hg : π z = spanIn z {g}) (hm : m ∈ z) (hm0 : m ≠ 0) (hgm : g ∈ radicalIn z {m}) :
    m ∈ monomials (pullback X π) z := by
  refine ⟨hm, hm0, ?_⟩
  refine spanIn_subset_radicalIn le_rfl (fun f hf => ?_) hm
  obtain ⟨R, hR, hdom, hfR⟩ := hf
  have hRz : R = z := hV.dom_eq hX hR hz hloc hdom ⟨le_refl _, subset_refl _⟩
  subst hRz
  rw [hg] at hfR
  exact spanIn_subset_radicalIn le_rfl (Set.singleton_subset_iff.mpr hgm) hm hfR

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_pow_mul_map_div_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hRB : ClosureNormalizationProperties k) (hCB : TransverseCutProperties k) {A : BallAppending.LocalizedFrame k} {K' : Type u}
    [Field K'] [Algebra k K'] {F' : TorusVarietyWithBoundary k K' A.j} {c' : PresentationChain F' F'.X} {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'}
    {φ : IdealSheaf k A.K} {r c : ℕ} (hRes : IsRestrictionToClosure A.F F' A.c c' ρ φ) (hφ : IsCoherentIdeal A.space φ)
    (hCut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) {z : Subalgebra k A.K} {z' : Subalgebra k K'}
    (hz' : z' ∈ F'.X) (hbel : LiesOverInClosure A.space ρ z' z) {g : K'} (hg : F'.π z' = spanIn z' {g}) {a b : A.K}
    (ha : a ∈ monomials (pullback A.space A.F.π) z) (hb : b ∈ monomials (pullback A.space A.F.π) z) (hab : IsUnitIn ξ (a / b)) :
    ∃ M : ℕ, g ^ M * ρ ⟨a / b, hab.1⟩ ∈ z' := by
  have hgz' : g ∈ z' := isCoherentIdeal_apply_subset hB hV F'.var F'.idl hz' (by rw [hg]; exact Submodule.subset_span rfl)
  obtain ⟨O', hO', hz'O', hO'X⟩ := hV.pt F'.var hz'
  obtain ⟨S', -, -, -, hS'⟩ := F'.idl O' hO' hO'X
  obtain ⟨O, hO, hzO, hOX⟩ := hV.pt A.F.var hbel.1
  have hOz : IsLocalizationOf O z := (hB.spec_iff.mp hzO).2
  have hOξ : O ≤ ξ := hOz.1.trans hbel.2.1
  obtain ⟨-, huniq, -, hcharts, -, -⟩ := hRB A.space ξ ρ A.F.var hRes.mem hRes.res
  obtain ⟨-, -, hiff, -⟩ := hcharts O hO hOX hOξ
  have hz'N : z' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)) := (hiff z').mpr ⟨by rw [← hRes.X_eq]; exact hz', z, hzO, hbel⟩
  refine exists_pow_mul_mem_of_forall_mem_localizationAt ⟨g, hgz'⟩ _ fun P hP hgP => ?_
  have h1 : localizationAt z' P ∈ spec z' := ⟨P, hP, rfl⟩
  have hloc1 : IsLocalSubalgebra (localizationAt z' P) := (hB.spec_iff.mp h1).1
  have hz'R : z' ≤ localizationAt z' P := le_localizationAt z' P
  have hgU : IsUnitIn (localizationAt z' P) g := isUnitIn_localizationAt hgP
  have hR'X : localizationAt z' P ∈ F'.X := ((hV.gen F'.var hz').mp h1).1
  have hR'O' : localizationAt z' P ∈ spec O' := hB.trans hz'O' h1
  have h1π : (1 : K') ∈ F'.π (localizationAt z' P) := by
    have hgπ : g ∈ F'.π (localizationAt z' P) := by
      rw [hS' _ hR'O']
      apply spanIn_subset_spanIn hz'R
      rw [← hS' z' hz'O', hg]
      exact Submodule.subset_span rfl
    rw [hS' _ hR'O'] at hgπ ⊢
    have := mul_mem_spanIn hgU.2.2 hgπ
    rwa [inv_mul_cancel₀ hgU.2.1] at this
  rw [hRes.π_eq _ hR'X] at h1π
  have hgen : ∃ R₁, ∃ f : ξ, LiesOverInClosure A.space ρ (localizationAt z' P) R₁ ∧ (f : A.K) ∈ φ R₁ ∧ IsUnitIn (localizationAt z' P) (ρ f) := by
    by_contra hno
    push_neg at hno
    have hsub : {w | ∃ R, LiesOverInClosure A.space ρ (localizationAt z' P) R ∧ w ∈ residueImageSet ρ (φ R)} ⊆ nonUnitsIn (localizationAt z' P) := by
      rintro w ⟨R, hbR, f, hf, rfl⟩
      refine ⟨hbR.2.2.1 ?_, hno R f hbR hf⟩
      exact mem_residueImage ρ hbR.2.1 (isCoherentIdeal_apply_subset hB hV A.F.var hφ hbR.1 hf)
    have h2 : (1 : K') ∈ nonUnitsIn (localizationAt z' P) := by
      rw [← hB.nonU_add hloc1]
      exact (Submodule.span_mono hsub) h1π
    exact h2.2 ⟨(localizationAt z' P).one_mem, one_ne_zero, by rw [inv_one]; exact (localizationAt z' P).one_mem⟩
  obtain ⟨R₁, f, hbel1, hfφ, hfU⟩ := hgen
  have hloc : IsLocalSubalgebra R₁ := isLocalSubalgebra_of_mem hB hV A.F.var hbel1.1
  have hfR : (f : A.K) ∈ R₁ := isCoherentIdeal_apply_subset hB hV A.F.var hφ hbel1.1 hfφ
  have hfU1 : IsUnitIn R₁ f := isUnitIn_of_dominates ρ hRes.res hbel1.2.1 hloc hbel1.2.2 hfR hfU
  have h1φ : (1 : A.K) ∈ φ R₁ := one_mem_of_isUnitIn_mem hV A.F.var hφ hbel1.1 hfφ hfU1
  have hcut1 := hCut R₁ hbel1.1 hbel1.2.1 h1φ
  obtain ⟨-, -, -, -, hunit, -⟩ := hCB A.F.π ξ R₁ ρ r c (isEssentiallyFiniteType_of_mem hV A.F.var hbel1.1)
    ((hV.gen A.F.var hbel1.1).mpr ⟨hRes.mem, hbel1.2.1⟩) hRes.res hcut1
  obtain ⟨-, R₂, hR₂O, hbel2⟩ := (hiff _).mp (hB.trans hz'N h1)
  have hR₁O : R₁ ∈ spec O := by rw [huniq _ R₁ R₂ hloc1 hbel1 hbel2]; exact hR₂O
  have hOR₁ : O ≤ R₁ := (hB.spec_iff.mp hR₁O).2.1
  have hzR₁ : z ≤ R₁ := le_of_dominates_residueImage ρ hRes.res hOz hOR₁ hbel1.2.1 hloc hbel.2.1 hbel.2.2.1 hz'R hbel1.2.2
  have hU1 := hunit a (mem_monomials_of_mem_monomials_pullback A.F.idl hO hOX hzO hR₁O hzR₁ ha) b (mem_monomials_of_mem_monomials_pullback A.F.idl hO hOX hzO hR₁O hzR₁ hb) hab
  exact hbel1.2.2.1 (mem_residueImage ρ hbel1.2.1 hU1.1)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end CoherentIdealPullback

section RenameMapAlgHom

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isOpenIn_self (F : TorusVarietyWithBoundary k K j) : IsOpenIn F.X F.X :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, _, hRA, hAX⟩ := F.inv R hR
    exact ⟨A, hA, hRA, hAX⟩⟩

theorem preserves_wordExpansion_of_isPresentationWordAt (hC : ChainProperties k) (hSA : PowerSeriesMapProperties k) {F : TorusVarietyWithBoundary k K j} (c : PresentationChain F F.X) {R : Subalgebra k K} (hR : R ∈ F.X)
    {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt R l) : Preserves (wordExpansion l).τ (R : Set K) :=
  hSA.word_keeps l R.zero_mem fun p hp => (hC.mapsCoeffsInto_of_isMember c F.var F.inv hR ((hC.word_ok c hR hl).1 p hp)).1

theorem isUnitMultiple_wordExpansion_of_mem_monomials (hC : ChainProperties k) (hSA : PowerSeriesMapProperties k) (hM : ModelProperties k) {F : TorusVarietyWithBoundary k K j} (c : PresentationChain F F.X) {R : Subalgebra k K}
    (hR : R ∈ F.X) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt R l) {m : K} (hm : m ∈ monomials (pullback F.X F.π) R) :
    IsUnitMultiple R (wordExpansion l).τ m :=
  hSA.word_scales l (fun p hp => (hC.mapsCoeffsInto_of_isMember c F.var F.inv hR ((hC.word_ok c hR hl).1 p hp)).1)
    fun p hp => ((hC.pi c (hM.self F).1 (isOpenIn_self F) F.inv).2 R hR p ((hC.word_ok c hR hl).1 p hp)).2 m hm

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K) [IsLocalRing z] {σ : Type}

theorem hasUnitCoeff_mul {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (z : Set K) P) (hQ : HasCoeffsIn (z : Set K) Q)
    (hP' : HasUnitCoeff z P) (hQ' : HasUnitCoeff z Q) : HasUnitCoeff z (P * Q) := by
  rw [hasUnitCoeff_iff_residueSeries_ne_zero z (hasCoeffsIn_mul z hP hQ), residueSeries_mul z hP hQ]
  exact mul_ne_zero ((hasUnitCoeff_iff_residueSeries_ne_zero z hP).mp hP') ((hasUnitCoeff_iff_residueSeries_ne_zero z hQ).mp hQ')

theorem hasUnitCoeff_one : HasUnitCoeff z (1 : MvPowerSeries σ K) :=
  ⟨0, by rw [coeff_zero_eq_constantCoeff, map_one]; exact ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩⟩

theorem hasUnitCoeff_pow {P : MvPowerSeries σ K} (hP : HasCoeffsIn (z : Set K) P) (hP' : HasUnitCoeff z P) (n : ℕ) : HasUnitCoeff z (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasUnitCoeff_one z
  | succ n ih => rw [pow_succ]; exact hasUnitCoeff_mul z (hasCoeffsIn_pow z hP n) hP ih hP'

theorem hasUnitCoeff_prod {ι : Type*} (s : Finset ι) (P : ι → MvPowerSeries σ K) (hP : ∀ i ∈ s, HasCoeffsIn (z : Set K) (P i))
    (hP' : ∀ i ∈ s, HasUnitCoeff z (P i)) : HasUnitCoeff z (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hasUnitCoeff_one z
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasUnitCoeff_mul z (hP a (Finset.mem_insert_self a s)) (hasCoeffsIn_prod z s P fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (hP' a (Finset.mem_insert_self a s)) (ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
        fun i hi => hP' i (Finset.mem_insert_of_mem hi))

theorem hasUnitCoeff_of_constantCoeff_eq_one {P : MvPowerSeries σ K} (h : constantCoeff P = 1) : HasUnitCoeff z P :=
  ⟨0, by rw [coeff_zero_eq_constantCoeff, h]; exact ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem prod_pow_C_inv_mul_map_mul_eq (T : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {N : ℕ} (x x' y y' : Fin N → K) (p q : Fin N → ℕ) :
    ∏ i, (C (x i)⁻¹ * T (x i * y i)) ^ p i * (C (x' i)⁻¹ * T (x' i * y' i)) ^ q i =
      C (∏ i, x i ^ p i * x' i ^ q i)⁻¹ * T (∏ i, x i ^ p i * x' i ^ q i) * T (∏ i, y i ^ p i * y' i ^ q i) := by
  rw [← Finset.prod_inv_distrib, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, mul_inv]
  rw [← inv_pow, ← inv_pow, map_pow C, map_pow C]
  ring

end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ σ' : Type} (e : σ ↪ σ')

noncomputable def renameMapAlgHom (P : MvPowerSeries σ K) : MvPowerSeries σ' K' := rename e (map ρ.toRingHom (liftCoeffsOrZero ξ P))

theorem renameMapAlgHom_mul {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (ξ : Set K) P) (hQ : HasCoeffsIn (ξ : Set K) Q) :
    renameMapAlgHom ξ ρ e (P * Q) = renameMapAlgHom ξ ρ e P * renameMapAlgHom ξ ρ e Q := by
  unfold renameMapAlgHom; rw [liftCoeffsOrZero_mul ξ hP hQ, map_mul, map_mul]

theorem renameMapAlgHom_C {c : K} (hc : c ∈ ξ) : renameMapAlgHom ξ ρ e (C c : MvPowerSeries σ K) = C (ρ ⟨c, hc⟩) := by
  unfold renameMapAlgHom; rw [liftCoeffsOrZero_C ξ hc, map_C, rename_C]; rfl

theorem renameMapSubalgebraVal_eq_renameMapAlgHom (z : Subalgebra k K) (z' : Subalgebra k K') (hzξ : z ≤ ξ) (ψ : z →+* z')
    (hψ : ∀ s : z, (ψ s : K') = ρ ⟨s, hzξ s.2⟩) {P : MvPowerSeries σ K} (hP : HasCoeffsIn (z : Set K) P) :
    renameMapSubalgebraVal z z' ψ e P = renameMapAlgHom ξ ρ e P := by
  unfold renameMapSubalgebraVal renameMapAlgHom
  rw [← rename_map, map_map]
  congr 1
  ext d
  rw [coeff_map, coeff_map, coeff_liftCoeffsOrZero z P d (hP d), coeff_liftCoeffsOrZero ξ P d (hzξ (hP d))]
  exact hψ _

theorem embDomain_equiv_surjective (e : σ ≃ σ') (d' : σ' →₀ ℕ) : ∃ d, Finsupp.embDomain e.toEmbedding d = d' :=
  ⟨Finsupp.equivMapDomain e.symm d', by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    simp⟩

theorem embDomain_equiv_eq_equivMapDomain (e : σ ≃ σ') (d : σ →₀ ℕ) : Finsupp.embDomain e.toEmbedding d = Finsupp.equivMapDomain e d := by
  rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]; rfl

theorem renameMapAlgHom_apply_eq_of_coeff (e : σ ≃ σ') (τ : K → MvPowerSeries σ K) (τ' : K' → MvPowerSeries σ' K') (f : ξ)
    (h : ∀ d, ∃ h : coeff d (τ f) ∈ ξ, coeff (Finsupp.equivMapDomain e d) (τ' (ρ f)) = ρ ⟨_, h⟩) :
    renameMapAlgHom ξ ρ e.toEmbedding (τ f) = τ' (ρ f) := by
  ext d'
  obtain ⟨d, rfl⟩ := embDomain_equiv_surjective e d'
  obtain ⟨hd, hd'⟩ := h d
  unfold renameMapAlgHom
  rw [coeff_embDomain_rename, coeff_map, coeff_liftCoeffsOrZero ξ _ d hd, embDomain_equiv_eq_equivMapDomain, hd']
  rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end RenameMapAlgHom

section MonomialSubmonoid

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_mono {S T : Set K} (h : S ⊆ T) {σ : Type} {P : MvPowerSeries σ K} (hP : HasCoeffsIn S P) : HasCoeffsIn T P :=
  fun d => h (hP d)

theorem pullback_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} (hπ : IsCoherentIdeal X π)
    {z : Subalgebra k K} : pullback X π z ⊆ z := by
  apply spanIn_subset
  rintro f ⟨R, hR, hdom, hf⟩
  exact hdom.1 (isCoherentIdeal_apply_subset hB hV hX hπ hR hf)

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ monomials π R) (hb : b ∈ monomials π R) :
    a * b ∈ monomials π R := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, p, hp⟩ := ha.2.2 hf
  obtain ⟨-, q, hq⟩ := hb.2.2 hf
  refine ⟨hfR, p + q, mem_spanIn_singleton_iff.2 ?_⟩
  obtain ⟨s, hs, es⟩ := mem_spanIn_singleton_iff.1 hp
  obtain ⟨t, ht, et⟩ := mem_spanIn_singleton_iff.1 hq
  exact ⟨s * t, R.mul_mem hs ht, by rw [pow_add, es, et]; ring⟩

theorem one_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) : (1 : K) ∈ monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨h hf, 1, mem_spanIn_singleton_iff.2 ⟨f, h hf, by ring⟩⟩⟩

theorem pow_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) {a : K} (ha : a ∈ monomials π R) (n : ℕ) :
    a ^ n ∈ monomials π R := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_monomials h
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih ha

theorem prod_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) {ι : Type*} (s : Finset ι) (a : ι → K)
    (ha : ∀ i ∈ s, a i ∈ monomials π R) : ∏ i ∈ s, a i ∈ monomials π R :=
  Finset.prod_induction _ (fun x => x ∈ monomials π R) (fun _ _ => mul_mem_monomials) (one_mem_monomials h) ha

end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K')

theorem map_inv_of_isUnitIn {x : K} (hx : IsUnitIn ξ x) : ρ ⟨x⁻¹, hx.2.2⟩ = (ρ ⟨x, hx.1⟩)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, show (⟨x⁻¹, hx.2.2⟩ * ⟨x, hx.1⟩ : ξ) = 1 from Subtype.ext (inv_mul_cancel₀ hx.2.1), map_one]

theorem map_ne_zero_of_isUnitIn (hres : IsResidueMap ξ ρ) {x : K} (hx : IsUnitIn ξ x) : ρ ⟨x, hx.1⟩ ≠ 0 :=
  fun h => ((hres.2 _).1 h) hx

theorem isUnitIn_of_residueImage_le {R : Subalgebra k K} {R' : Subalgebra k K'} (hle : residueImage ρ R ≤ R') {y : K'} (hy : IsUnitIn (residueImage ρ R) y) :
    IsUnitIn R' y := ⟨hle hy.1, hy.2.1, hle hy.2.2⟩

end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ σ' : Type}

theorem C_inv_mul_map_mul_map_eq_of_eq_mul (T : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {a b x UN UD : K} (hb : b ≠ 0) (hx : a = x * b) :
    C a⁻¹ * T a * T UN * T UD = C x⁻¹ * T x * (C b⁻¹ * T b * T UD) * T UN := by
  subst hx
  rw [mul_inv, map_mul, map_mul]
  ring

theorem C_inv_mul_map_mul_eq_of_mul_map_eq (T' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ' K') {gM y uN uD : K'} {Pn Pd : MvPowerSeries σ' K'}
    (h : Pn * T' uD = C y⁻¹ * T' y * Pd * T' uN) :
    C (gM * y)⁻¹ * T' (gM * y * uN) * Pd = C gM⁻¹ * T' (gM * uD) * Pn := by
  rw [mul_inv, map_mul, map_mul, map_mul, map_mul]
  linear_combination (-(C gM⁻¹ * T' gM)) * h

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end MonomialSubmonoid

end MonomialSubmonoid

section RankCodimensionRestriction

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

theorem C_inv_mul_map_mul_eq_of_map_eq_C_mul {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type} (T : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    {m v : K} {s : MvPowerSeries σ K} (hm0 : m ≠ 0) (hsc : T m = C m * s) : C m⁻¹ * T (m * v) = s * T v := by
  rw [map_mul, hsc, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hm0, map_one, one_mul]

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem rankCodimAt_of_isRestrictionToClosure (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) (hC : ChainProperties k) (hSA : PowerSeriesMapProperties k) (hSnc : RegularParameterProperties k)
    (hRB : ClosureNormalizationProperties k) (hCB : TransverseCutProperties k) (hCA : CodimLEIffRankEverywhere k) (hWR : RestrictionWordsExist k)
    (A : BallAppending.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : TorusVarietyWithBoundary k K' A.j) (c' : PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : IdealSheaf k A.K) (r c m : ℕ) (hRes : IsRestrictionToClosure A.F F' A.c c' ρ φ)
    (hpp : CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F') (hφ : IsCoherentIdeal A.space φ)
    (hCut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) (h1 : (1 : A.K) ∈ φ ξ) (hcod : A.HasCodimLE m)
    (z' : Subalgebra k K') (hz' : z' ∈ F'.X) : RankCodimAt c' z' m := by
  classical
  have hz'' := hz'
  rw [hRes.X_eq] at hz''
  obtain ⟨z, hbel, -⟩ := hz''
  have hzX := hbel.1
  have hzξ : z ≤ ξ := hbel.2.1
  have hdom := hbel.2.2
  have hzloc := isLocalSubalgebra_of_mem hB hV A.F.var hzX
  have hz'loc := isLocalSubalgebra_of_mem hB hV F'.var hz'
  haveI : IsLocalRing z := hB.loc_iff.mp hzloc
  haveI : IsLocalRing z' := hB.loc_iff.mp hz'loc
  rcases (hCA A m).mp hcod z hzX with ⟨mm, hmm, q, hq, hqu⟩ | ⟨l, hl, N, n, u, n', u', htr, hmem, hR⟩
  · obtain ⟨mm', hmm', hr⟩ := exists_mem_right_of_forall₂ hRes.lifts hmm
    obtain ⟨q', hq', hi⟩ := (hr z' hz' z hbel).2 q hq
    exact Or.inl ⟨mm', hmm', q', hq', isUnitIn_radius_of_inducesPresentation ρ hzξ (fun f hf => hdom.1 ⟨⟨f, hzξ hf⟩, hf, rfl⟩) hi hqu⟩
  obtain ⟨l', hl', e, hcoef⟩ := hWR A K' F' c' ξ ρ φ hRes z' hz' z hbel l hl
  obtain ⟨T, hT, -⟩ := hSA.word_hom l
  obtain ⟨T', hT', -⟩ := hSA.word_hom l'
  have hξloc := isLocalSubalgebra_of_mem hB hV A.F.var hRes.mem
  have hEξ := isEssentiallyFiniteType_of_mem hV A.F.var hRes.mem
  have hcutξ := hCut ξ hRes.mem le_rfl h1
  obtain ⟨htrK, -, -, -, -, -⟩ := hCB A.F.π ξ ξ ρ r c hEξ (hB.self hξloc) hRes.res hcutξ
  obtain ⟨Cξ, -, hsncC, hCr, -⟩ := hcutξ
  obtain ⟨O, hO, hzO, hOX⟩ := hV.pt A.F.var hzX
  have hξO : ξ ∈ spec O := hV.chart_mem A.F.var hOX hRes.mem ((hB.spec_iff.mp hzO).2.1.trans hzξ)
  have hexp : ∀ x ∈ monomials (pullback A.space A.F.π) z, ∃ a : Fin Cξ.r → ℕ, IsUnitIn ξ (x / ∏ i, (Cξ.e i : A.K) ^ a i) := by
    intro x hx
    have h2 := mem_monomials_of_mem_monomials_pullback A.F.idl hO hOX hzO hξO hzξ hx
    exact hSnc.mono Cξ hEξ hsncC x h2.1 h2.2.1 h2.2.2
  choose a ha using fun i => hexp (n i) (hmem i).1
  choose a' ha' using fun i => hexp (n' i) (hmem i).2.1
  obtain ⟨kk, hker, hinj⟩ := exists_injective_kernel_vectors N Cξ.r (fun i l => (a i l : ℤ) - a' i l)
  have hn0 : ∀ i, n i ≠ 0 := fun i => (hmem i).1.2.1
  have hn0' : ∀ i, n' i ≠ 0 := fun i => (hmem i).2.1.2.1
  set pa : Fin (N - Cξ.r) → A.K := fun j => ∏ i, n i ^ (kk j i).toNat * n' i ^ (-kk j i).toNat with hpa_def
  set pb : Fin (N - Cξ.r) → A.K := fun j => ∏ i, n' i ^ (kk j i).toNat * n i ^ (-kk j i).toNat with hpb_def
  have hx : ∀ j, IsUnitIn ξ (pa j / pb j) := fun j => by
    rw [hpa_def, hpb_def]; simp only
    rw [prod_toNat_div_prod_toNat_eq_prod_div_zpow hn0 hn0' kk j]
    exact isUnitIn_prod_div_zpow_of_mem_kernel ξ n n' hn0 hn0' Cξ.e a a' ha ha' kk hker j
  have hpull := pullback_subset hB hV A.F.var A.F.idl (z := z)
  have hpa : ∀ j, pa j ∈ monomials (pullback A.space A.F.π) z := fun j =>
    prod_mem_monomials hpull _ _ fun i _ => mul_mem_monomials (pow_mem_monomials hpull (hmem i).1 _) (pow_mem_monomials hpull (hmem i).2.1 _)
  have hpb : ∀ j, pb j ∈ monomials (pullback A.space A.F.π) z := fun j =>
    prod_mem_monomials hpull _ _ fun i _ => mul_mem_monomials (pow_mem_monomials hpull (hmem i).2.1 _) (pow_mem_monomials hpull (hmem i).1 _)
  have hxinv : ∀ j, IsUnitIn ξ (pb j / pa j) := fun j => by
    have h := hx j
    rw [← inv_div]
    exact ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩
  obtain ⟨g, hg⟩ := hpp z' hz'
  have hgz' : g ∈ z' := isCoherentIdeal_apply_subset hB hV F'.var F'.idl hz' (by rw [hg]; exact Submodule.subset_span rfl)
  have hg0 : g ≠ 0 := by
    obtain ⟨O', hO', hz'O', hO'X⟩ := hV.pt F'.var hz'
    obtain ⟨S', -, -, ⟨f, hfS, hf0⟩, hS'⟩ := F'.idl O' hO' hO'X
    intro h0
    have hf : f ∈ F'.π z' := by rw [hS' z' hz'O']; exact Submodule.subset_span hfS
    rw [hg] at hf
    obtain ⟨b, -, hb⟩ := mem_spanIn_singleton_iff.1 hf
    exact hf0 (by rw [hb, h0, mul_zero])
  choose M hMp using fun j => exists_pow_mul_map_div_mem hB hV hRB hCB hRes hφ hCut hz' hbel hg (hpa j) (hpb j) (hx j)
  choose M' hMp' using fun j => exists_pow_mul_map_div_mem hB hV hRB hCB hRes hφ hCut hz' hbel hg (hpb j) (hpa j) (hxinv j)
  set y : Fin (N - Cξ.r) → K' := fun j => ρ ⟨pa j / pb j, (hx j).1⟩ with hy_def
  have hyy : ∀ j, y j * ρ ⟨pb j / pa j, (hxinv j).1⟩ = 1 := fun j => by
    have h0a := (hpa j).2.1
    have h0b := (hpb j).2.1
    rw [hy_def]; simp only
    rw [← map_mul, show (⟨pa j / pb j, (hx j).1⟩ * ⟨pb j / pa j, (hxinv j).1⟩ : ξ) = 1 from
      Subtype.ext (by show pa j / pb j * (pb j / pa j) = 1; field_simp), map_one]
  set UN : Fin (N - Cξ.r) → A.K := fun j => ∏ i, u i ^ (kk j i).toNat * u' i ^ (-kk j i).toNat with hUN_def
  set UD : Fin (N - Cξ.r) → A.K := fun j => ∏ i, u' i ^ (kk j i).toNat * u i ^ (-kk j i).toNat with hUD_def
  have hUN : ∀ j, UN j ∈ z := fun j => Subalgebra.prod_mem _ fun i _ =>
    z.mul_mem (z.pow_mem (hmem i).2.2.1 _) (z.pow_mem (hmem i).2.2.2.1 _)
  have hUD : ∀ j, UD j ∈ z := fun j => Subalgebra.prod_mem _ fun i _ =>
    z.mul_mem (z.pow_mem (hmem i).2.2.2.1 _) (z.pow_mem (hmem i).2.2.1 _)
  set nn : Fin (N - Cξ.r) → K' := fun j => g ^ M j * y j with hnn_def
  set dd : Fin (N - Cξ.r) → K' := fun j => g ^ M j with hdd_def
  set uu : Fin (N - Cξ.r) → K' := fun j => ρ ⟨UN j, hzξ (hUN j)⟩ with huu_def
  set uu' : Fin (N - Cξ.r) → K' := fun j => ρ ⟨UD j, hzξ (hUD j)⟩ with huu'_def
  have hkz := preserves_wordExpansion_of_isPresentationWordAt hC hSA A.c hzX hl
  have hkz' := preserves_wordExpansion_of_isPresentationWordAt hC hSA c' hz' hl'
  have hUC : ∀ (f : A.K) (hf : f ∈ z), HasUnitCoeff z ((wordExpansion l).τ f) → HasUnitCoeff z' ((wordExpansion l').τ (ρ ⟨f, hzξ hf⟩)) := by
    rintro f hf ⟨d, hd⟩
    obtain ⟨hcd, hcd'⟩ := hcoef ⟨f, hzξ hf⟩ d
    refine ⟨Finsupp.equivMapDomain e d, ?_⟩
    rw [hcd']
    exact isUnitIn_of_residueImage_le ρ hdom.1 (isUnitIn_residueImage ρ hRes.res hzξ hd)
  have hUCprod : ∀ (v v' : Fin N → A.K) (hv : ∀ i, v i ∈ z) (hv' : ∀ i, v' i ∈ z)
      (hvu : ∀ i, HasUnitCoeff z ((wordExpansion l).τ (v i))) (hvu' : ∀ i, HasUnitCoeff z ((wordExpansion l).τ (v' i))) (p q : Fin N → ℕ),
      HasUnitCoeff z ((wordExpansion l).τ (∏ i, v i ^ p i * v' i ^ q i)) := by
    intro v v' hv hv' hvu hvu' p q
    rw [← hT, map_prod]
    have c1 : ∀ i, HasCoeffsIn (z : Set A.K) (T (v i)) := fun i => by rw [hT]; exact hkz _ (hv i)
    have c2 : ∀ i, HasCoeffsIn (z : Set A.K) (T (v' i)) := fun i => by rw [hT]; exact hkz _ (hv' i)
    refine hasUnitCoeff_prod z _ _ (fun i _ => ?_) (fun i _ => ?_)
    · rw [map_mul, map_pow, map_pow]; exact hasCoeffsIn_mul z (hasCoeffsIn_pow z (c1 i) _) (hasCoeffsIn_pow z (c2 i) _)
    · rw [map_mul, map_pow, map_pow]
      exact hasUnitCoeff_mul z (hasCoeffsIn_pow z (c1 i) _) (hasCoeffsIn_pow z (c2 i) _)
        (hasUnitCoeff_pow z (c1 i) (by rw [hT]; exact hvu i) _) (hasUnitCoeff_pow z (c2 i) (by rw [hT]; exact hvu' i) _)
  have hucN : ∀ j, HasUnitCoeff z' ((wordExpansion l').τ (uu j)) := fun j =>
    hUC _ (hUN j) (hUCprod u u' (fun i => (hmem i).2.2.1) (fun i => (hmem i).2.2.2.1)
      (fun i => (hmem i).2.2.2.2.1) (fun i => (hmem i).2.2.2.2.2) _ _)
  have hucD : ∀ j, HasUnitCoeff z' ((wordExpansion l').τ (uu' j)) := fun j =>
    hUC _ (hUD j) (hUCprod u' u (fun i => (hmem i).2.2.2.1) (fun i => (hmem i).2.2.1)
      (fun i => (hmem i).2.2.2.2.2) (fun i => (hmem i).2.2.2.2.1) _ _)
  have hmonoN : ∀ j, nn j ∈ monomials (pullback F'.X F'.π) z' := fun j => by
    refine mem_monomials_pullback_of_mem_radicalIn hV F'.var hz' hz'loc hg (hMp j) (mul_ne_zero (pow_ne_zero _ hg0)
      (map_ne_zero_of_isUnitIn ρ hRes.res (hx j))) ⟨hgz', M j + M' j, mem_spanIn_singleton_iff.2 ⟨g ^ M' j * ρ ⟨pb j / pa j, (hxinv j).1⟩,
        hMp' j, ?_⟩⟩
    rw [pow_add, hnn_def]; simp only
    linear_combination (-(g ^ M j * g ^ M' j)) * hyy j
  have hmonoD : ∀ j, dd j ∈ monomials (pullback F'.X F'.π) z' := fun j =>
    mem_monomials_pullback_of_mem_radicalIn hV F'.var hz' hz'loc hg (z'.pow_mem hgz' _) (pow_ne_zero _ hg0)
      ⟨hgz', M j, mem_spanIn_singleton_iff.2 ⟨1, z'.one_mem, (one_mul _).symm⟩⟩
  have huuz : ∀ j, uu j ∈ z' := fun j => hdom.1 (mem_residueImage ρ hzξ (hUN j))
  have huu'z : ∀ j, uu' j ∈ z' := fun j => hdom.1 (mem_residueImage ρ hzξ (hUD j))
  refine Or.inr ⟨l', hl', N - Cξ.r, nn, uu, dd, uu', ?_, fun j => ⟨hmonoN j, hmonoD j, huuz j, huu'z j, hucN j, hucD j⟩, ?_⟩
  · have hlt : Algebra.trdeg k K' < Cardinal.aleph0 :=
      lt_of_le_of_lt (self_le_add_left _ _) ((htrK ▸ htr).trans_lt (Cardinal.nat_lt_aleph0 _))
    obtain ⟨t0, ht0⟩ := Cardinal.lt_aleph0.mp hlt
    rw [ht0] at htrK ⊢
    rw [htrK] at htr
    have h2 : r + c + t0 ≤ N + m := by exact_mod_cast htr
    have h3 : t0 ≤ N - Cξ.r + m := by omega
    exact_mod_cast h3
  · let ψ : z →+* z' := (ρ.toRingHom.comp (Subalgebra.inclusion hzξ).toRingHom).codRestrict z'
      (fun s => hdom.1 (mem_residueImage ρ hzξ s.2))
    have hψ : ∀ s : z, (ψ s : K') = ρ ⟨s, hzξ s.2⟩ := fun s => rfl
    haveI : IsLocalHom ψ := ⟨fun s hs => by
      have h2 : IsUnitIn z' ((ψ s : z') : K') := (isUnitIn_iff_isUnit z' (ψ s)).mpr hs
      rw [hψ] at h2
      exact (isUnitIn_iff_isUnit z s).mp (isUnitIn_of_dominates ρ hRes.res hzξ hzloc hdom s.2 h2)⟩
    have hFz : ∀ i, HasCoeffsIn (z : Set A.K) (C (n i)⁻¹ * (wordExpansion l).τ (n i * u i)) := fun i => (hR.1 i).1
    have hGz : ∀ i, HasCoeffsIn (z : Set A.K) (C (n' i)⁻¹ * (wordExpansion l).τ (n' i * u' i)) := fun i => (hR.1 i).2.1
    choose sN hsN hsN1 hsNe using fun j => isUnitMultiple_wordExpansion_of_mem_monomials hC hSA hM c' hz' hl' (hmonoN j)
    choose sD hsD hsD1 hsDe using fun j => isUnitMultiple_wordExpansion_of_mem_monomials hC hSA hM c' hz' hl' (hmonoD j)
    have eF : ∀ j, C (nn j)⁻¹ * (wordExpansion l').τ (nn j * uu j) = sN j * (wordExpansion l').τ (uu j) := fun j => by
      rw [← hT', ← hT']; exact C_inv_mul_map_mul_eq_of_map_eq_C_mul T' (hmonoN j).2.1 (by rw [hT']; exact hsNe j)
    have eG : ∀ j, C (dd j)⁻¹ * (wordExpansion l').τ (dd j * uu' j) = sD j * (wordExpansion l').τ (uu' j) := fun j => by
      rw [← hT', ← hT']; exact C_inv_mul_map_mul_eq_of_map_eq_C_mul T' (hmonoD j).2.1 (by rw [hT']; exact hsDe j)
    have cT : ∀ f (hf : f ∈ ξ), HasCoeffsIn (ξ : Set A.K) (T f) := fun f hf d => by rw [hT]; exact (hcoef ⟨f, hf⟩ d).1
    have hΦT : ∀ f (hf : f ∈ ξ), renameMapAlgHom ξ ρ e.toEmbedding (T f) = T' (ρ ⟨f, hf⟩) := fun f hf => by
      rw [hT, hT']; exact renameMapAlgHom_apply_eq_of_coeff ξ ρ e (wordExpansion l).τ (wordExpansion l').τ ⟨f, hf⟩ (hcoef ⟨f, hf⟩)
    refine ratiosAlgIndependent_of_laurentMonomial_rescale z z' ψ e.toEmbedding hR kk hinj _ _ (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
    · show HasCoeffsIn (z' : Set K') (C (nn j)⁻¹ * (wordExpansion l').τ (nn j * uu j))
      rw [eF j]; exact hasCoeffsIn_mul z' (hsN j) (hkz' _ (huuz j))
    · show HasCoeffsIn (z' : Set K') (C (dd j)⁻¹ * (wordExpansion l').τ (dd j * uu' j))
      rw [eG j]; exact hasCoeffsIn_mul z' (hsD j) (hkz' _ (huu'z j))
    · show HasUnitCoeff z' (C (dd j)⁻¹ * (wordExpansion l').τ (dd j * uu' j))
      rw [eG j]; exact hasUnitCoeff_mul z' (hsD j) (hkz' _ (huu'z j)) (hasUnitCoeff_of_constantCoeff_eq_one z' (hsD1 j)) (hucD j)
    · show C (nn j)⁻¹ * (wordExpansion l').τ (nn j * uu j) * _ = C (dd j)⁻¹ * (wordExpansion l').τ (dd j * uu' j) * _
      have cN : HasCoeffsIn (z : Set A.K) (laurentMonomialNum (fun i => C (n i)⁻¹ * (wordExpansion l).τ (n i * u i))
          (fun i => C (n' i)⁻¹ * (wordExpansion l).τ (n' i * u' i)) kk j) :=
        hasCoeffsIn_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hFz i) _) (hasCoeffsIn_pow z (hGz i) _)
      have cD : HasCoeffsIn (z : Set A.K) (laurentMonomialDen (fun i => C (n i)⁻¹ * (wordExpansion l).τ (n i * u i))
          (fun i => C (n' i)⁻¹ * (wordExpansion l).τ (n' i * u' i)) kk j) :=
        hasCoeffsIn_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hGz i) _) (hasCoeffsIn_pow z (hFz i) _)
      rw [renameMapSubalgebraVal_eq_renameMapAlgHom ξ ρ e.toEmbedding z z' hzξ ψ hψ cN, renameMapSubalgebraVal_eq_renameMapAlgHom ξ ρ e.toEmbedding z z' hzξ ψ hψ cD]
      have hnum : laurentMonomialNum (fun i => C (n i)⁻¹ * (wordExpansion l).τ (n i * u i)) (fun i => C (n' i)⁻¹ * (wordExpansion l).τ (n' i * u' i)) kk j =
          C (pa j)⁻¹ * T (pa j) * T (UN j) := by
        unfold laurentMonomialNum; simp only [← hT]; exact prod_pow_C_inv_mul_map_mul_eq T n n' u u' _ _
      have hden : laurentMonomialDen (fun i => C (n i)⁻¹ * (wordExpansion l).τ (n i * u i)) (fun i => C (n' i)⁻¹ * (wordExpansion l).τ (n' i * u' i)) kk j =
          C (pb j)⁻¹ * T (pb j) * T (UD j) := by
        unfold laurentMonomialDen; simp only [← hT]; exact prod_pow_C_inv_mul_map_mul_eq T n' n u' u _ _
      have hI2 := C_inv_mul_map_mul_map_eq_of_eq_mul T (UN := UN j) (UD := UD j) (hpb j).2.1 (div_mul_cancel₀ (pa j) (hpb j).2.1).symm
      rw [← hnum, ← hden] at hI2
      have hΦ := congrArg (renameMapAlgHom ξ ρ e.toEmbedding) hI2
      have hxi : (pa j / pb j)⁻¹ ∈ ξ := (hx j).2.2
      have hx1 : pa j / pb j ∈ ξ := (hx j).1
      have cNξ := hasCoeffsIn_mono (fun x hx => hzξ hx) cN
      have cDξ := hasCoeffsIn_mono (fun x hx => hzξ hx) cD
      rw [renameMapAlgHom_mul ξ ρ _ cNξ (cT _ (hzξ (hUD j))),
        renameMapAlgHom_mul ξ ρ _ (hasCoeffsIn_mul ξ (hasCoeffsIn_mul ξ (hasCoeffsIn_C ξ hxi) (cT _ hx1)) cDξ) (cT _ (hzξ (hUN j))),
        renameMapAlgHom_mul ξ ρ _ (hasCoeffsIn_mul ξ (hasCoeffsIn_C ξ hxi) (cT _ hx1)) cDξ,
        renameMapAlgHom_mul ξ ρ _ (hasCoeffsIn_C ξ hxi) (cT _ hx1), renameMapAlgHom_C ξ ρ _ hxi,
        hΦT _ (hzξ (hUD j)), hΦT _ hx1, hΦT _ (hzξ (hUN j)), map_inv_of_isUnitIn ρ (hx j)] at hΦ
      simp only [← hT']
      exact C_inv_mul_map_mul_eq_of_mul_map_eq T' hΦ

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end RankCodimensionRestriction

section CodimensionBoundOnRestriction

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEOnRestriction_of_codimLEOfRankCodim (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hC : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hSnc : GaussPointCharts.RegularParameterProperties k) (hRB : GaussPointCharts.ClosureNormalizationProperties k) (hCB : GaussPointCharts.TransverseCutProperties k) (hCA : BallFamilies.CodimLEIffRankEverywhere k)
    (hRC : BallFamilies.CodimLEOfRankCodim k) (hWR : BallFamilies.RestrictionWordsExist k) : BallFamilies.CodimLEOnRestriction k := by
  intro A K' _ _ F' c' ξ ρ φ r c m hRes hpp hφ hCut h1 hcod w hw
  obtain ⟨z', hz', hwz⟩ := hw.2.2
  have hcodz := rankCodimAt_of_isRestrictionToClosure hB hV hM hC hSA hSnc hRB hCB hCA hWR A K' F' c' ξ ρ φ r c m hRes hpp hφ hCut h1 hcod
    z' hz'
  exact hRC K' A.j F' F'.X F'.X c' F'.X (hM.self F').1 (isOpenIn_self F') F'.inv (Or.inl rfl) w hw z' hz' hwz m
    hcodz

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CodimensionBoundOnRestriction
