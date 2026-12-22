module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogRegularAtCenter
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.MonomialSubmodules

@[expose] public section

section RestrictionCenter

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (a : Subalgebra k K) : Dominates a a := ⟨le_rfl, le_rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : IsUnitIn (R.map i) (i f) ↔ IsUnitIn R f := by
  have inj : Function.Injective i := i.toRingHom.injective
  have mem : ∀ g, i g ∈ R.map i ↔ g ∈ R := fun g =>
    ⟨fun h => by obtain ⟨x, hx, e⟩ := Subalgebra.mem_map.1 h; rw [← inj e]; exact hx,
     fun h => Subalgebra.mem_map.2 ⟨g, h, rfl⟩⟩
  unfold IsUnitIn
  rw [mem, ← map_inv₀, mem]
  simp only [ne_eq, map_eq_zero_iff i inj]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R : Subalgebra k K') {f : K} (hf : f ∈ R.comap i) :
    IsUnitIn (R.comap i) f ↔ IsUnitIn R (i f) := by
  have inj : Function.Injective i := i.toRingHom.injective
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero_iff i inj]

theorem dominates_map (i : K →ₐ[k] K') {R S : Subalgebra k K} (h : Dominates R S) :
    Dominates (R.map i) (S.map i) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hu⟩
  obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hx
  have : s ∈ nonUnitsIn S := ⟨hs, fun h' => hu ((isUnitIn_map_iff i S s).2 h')⟩
  obtain ⟨h1, h2⟩ := h.2 this
  exact ⟨Subalgebra.mem_map.2 ⟨s, h1, rfl⟩, fun h' => h2 ((isUnitIn_map_iff i R s).1 h')⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates R' (R.map i)) :
    Dominates (R'.comap i) R := by
  refine ⟨fun f hf => h.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩), ?_⟩
  rintro f ⟨hf, hu⟩
  have hm : i f ∈ nonUnitsIn (R.map i) :=
    ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, fun h' => hu ((isUnitIn_map_iff i R f).1 h')⟩
  obtain ⟨h1, h2⟩ := h.2 hm
  exact ⟨h1, fun h' => h2 ((isUnitIn_comap_iff i R' h1).1 h')⟩

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalSubalgebras.IsLocalSubalgebra R') : BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  have hx1 : (1 : K) - x ∈ R'.comap i := sub_mem (one_mem _) hx
  rcases h (i x) hx with a | a
  · exact Or.inl ((isUnitIn_comap_iff i R' hx).2 a)
  · refine Or.inr ((isUnitIn_comap_iff i R' hx1).2 ?_)
    simpa using a

theorem hasCenter_of_restriction_of_dominates_map {i : K →ₐ[k] K'} {w' : SeminormPoint k K'} {w : SeminormPoint k K} (hr : w.R = w'.R.comap i ∧ ∀ f, w.v f = w'.v (i f))
    {z' : Subalgebra k K'} {y : Subalgebra k K} (hc : w'.HasCenterOn z') (hd : Dominates z' (y.map i)) : w.HasCenterOn y := by
  have hmap : ∀ f ∈ y, i f ∈ z' := fun f hf => hd.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hc.1 (hmap f hf)
  · rw [hr.2 f]
    refine ⟨(hc.2 _ (hmap f hf)).1, ?_⟩
    rw [(hc.2 _ (hmap f hf)).2]
    constructor
    · intro h hu
      exact h (hd.1 ((isUnitIn_map_iff i y f).2 hu).2.2 |> fun hinv => ⟨hmap f hf, ((isUnitIn_map_iff i y f).2 hu).2.1, hinv⟩)
    · intro h hu
      obtain ⟨-, h2⟩ := hd.2 ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, fun h' => h ((isUnitIn_map_iff i y f).1 h')⟩
      exact h2 hu
end

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end RestrictionCenter

section IteratedPullbackIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isLocalSubalgebra_of_mem (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX hR
  exact (L.base.spec_iff.1 hA).1

theorem eq_of_dominates_map (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R R₁ : Subalgebra k K}
    (hR : R ∈ X) (hR₁ : R₁ ∈ X) {S : Subalgebra k K'} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (h₁ : Dominates S (R.map i))
    (h₂ : Dominates S (R₁.map i)) : R = R₁ :=
  L.var.dom_eq hX hR hR₁ (isLocalSubalgebra_comap i hS) (dominates_comap_of_dominates_map i h₁) (dominates_comap_of_dominates_map i h₂)

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : spanIn S (spanIn R A) = spanIn S A :=
  congrArg (fun M : Submodule S K => (M : Set K)) (span_span_of_le h A)

theorem pullbackIdeal_apply_eq_spanIn_image (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    {S : Subalgebra k K'} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (h : Dominates S (R.map i)) (J : IdealSheaf k K) :
    pullbackIdeal i X J S = spanIn S (i '' J R) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R₁, hR₁, hd, f, hf, rfl⟩
    rw [eq_of_dominates_map L i hX hR₁ hR hS hd h] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, h, f, hf, rfl⟩

theorem pullback_pullbackIdeal_eq_spanIn_image (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} {X' : BirationalSpace k K'} (hX : IsNormalSeparatedVariety X)
    (hX' : IsNormalSeparatedVariety X') {R : Subalgebra k K} (hR : R ∈ X) {R' : Subalgebra k K'} (hR' : R' ∈ X')
    (hR'd : Dominates R' (R.map i)) {S : Subalgebra k K'} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR' : Dominates S R') (J : IdealSheaf k K) :
    pullback X' (pullbackIdeal i X J) S = spanIn S (i '' J R) := by
  rw [L.idls.pull_at hX' hR' hS hSR', pullbackIdeal_apply_eq_spanIn_image L i hX hR (isLocalSubalgebra_of_mem L hX' hR') hR'd, spanIn_spanIn_of_le hSR'.1]

theorem map_mem_spanIn_image {x : Subalgebra k K} {S : Subalgebra k K'} (i : K →ₐ[k] K') (hxS : ∀ r ∈ x, i r ∈ S)
    {A : Set K} {f : K} (hf : f ∈ spanIn x A) : i f ∈ spanIn S (i '' A) := by
  have hf' : f ∈ Submodule.span x A := hf
  clear hf
  show i f ∈ Submodule.span S (i '' A)
  induction hf' using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    show i ((r : K) * a) ∈ _
    rw [map_mul]
    exact Submodule.smul_mem _ (⟨i r, hxS r r.2⟩ : S) ha

theorem spanIn_eq_singleton_of_subset {S : Subalgebra k K} {A : Set K} {g : K} (h1 : A ⊆ spanIn S {g}) (h2 : g ∈ spanIn S A) :
    spanIn S A = spanIn S {g} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.2 h1
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 h2)

theorem pullback_pullbackIdeal_eq_spanIn_singleton (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} {X' : BirationalSpace k K'} (hX : IsNormalSeparatedVariety X)
    (hX' : IsNormalSeparatedVariety X') {J : IdealSheaf k K} {x R : Subalgebra k K} {g : K} (hR : R ∈ X) (hx : BirationalSubalgebras.IsLocalSubalgebra x)
    (hxR : Dominates x R) (hg : pullback X J x = spanIn x {g}) {S R' : Subalgebra k K'} {R₁ : Subalgebra k K}
    (hR₁ : R₁ ∈ X) (hR' : R' ∈ X') (hR'd : Dominates R' (R₁.map i)) (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR' : Dominates S R')
    (hSx : Dominates S (x.map i)) : pullback X' (pullbackIdeal i X J) S = spanIn S {i g} := by
  have e : R₁ = R := eq_of_dominates_map L i hX hR₁ hR hS (dominates_trans hSR' hR'd) (dominates_trans hSx (dominates_map i hxR))
  subst e
  rw [pullback_pullbackIdeal_eq_spanIn_image L i hX hX' hR₁ hR' hR'd hS hSR']
  have hxS : ∀ r ∈ x, i r ∈ S := fun r hr => hSx.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  have hJ : pullback X J x = spanIn x (J R₁) := L.idls.pull_at hX hR₁ hx hxR
  apply spanIn_eq_singleton_of_subset
  · rintro _ ⟨f, hf, rfl⟩
    have : f ∈ spanIn x {g} := by rw [← hg, hJ]; exact Submodule.subset_span hf
    have := map_mem_spanIn_image i hxS this
    simpa using this
  · have : g ∈ spanIn x (J R₁) := by rw [← hJ, hg]; exact Submodule.subset_span rfl
    exact map_mem_spanIn_image i hxS this
end

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end IteratedPullbackIdeal

section MonomialsRadical

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m f : K} : f ∈ spanIn R {m} ↔ ∃ r ∈ R, f = r * m := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem subset_radicalIn_of_eq_spanIn {S : Subalgebra k K} {P : Set K} {p m : K} (hP : P = spanIn S {p}) (hp : p ∈ radicalIn S {m}) :
    P ⊆ radicalIn S {m} := by
  intro f hf
  rw [hP, mem_spanIn_singleton_iff] at hf
  obtain ⟨r, hr, rfl⟩ := hf
  obtain ⟨hpS, n, hn⟩ := hp
  rw [mem_spanIn_singleton_iff] at hn
  obtain ⟨s, hs, e⟩ := hn
  refine ⟨mul_mem hr hpS, n, mem_spanIn_singleton_iff.2 ⟨r ^ n * s, mul_mem (pow_mem hr n) hs, ?_⟩⟩
  rw [mul_pow, e]
  ring

theorem mem_monomials_of_mem_radicalIn {X : BirationalSpace k K} {π : IdealSheaf k K} {S : Subalgebra k K} {p m : K}
    (hP : pullback X π S = spanIn S {p}) (hm : m ∈ S) (h0 : m ≠ 0) (hp : p ∈ radicalIn S {m}) : m ∈ monomials (pullback X π) S :=
  ⟨hm, h0, subset_radicalIn_of_eq_spanIn hP hp⟩

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ monomials π R) (hb : b ∈ monomials π R) :
    a * b ∈ monomials π R := by
  refine ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := ha.2.2 hf
  obtain ⟨-, n', hn'⟩ := hb.2.2 hf
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  obtain ⟨r', hr', e'⟩ := mem_spanIn_singleton_iff.1 hn'
  exact ⟨hfR, n + n', mem_spanIn_singleton_iff.2 ⟨r * r', mul_mem hr hr', by rw [pow_add, e, e']; ring⟩⟩

theorem pow_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {a : K} (ha : a ∈ monomials π R) :
    ∀ n : ℕ, 0 < n → a ^ n ∈ monomials π R
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simpa using ha
  | n + 2, _ => by
    rw [pow_succ]
    exact mul_mem_monomials (pow_mem_monomials ha (n + 1) (Nat.succ_pos _)) ha

theorem pullback_congr {X : BirationalSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ X, I R = J R) (S : Subalgebra k K) :
    pullback X I S = pullback X J S := by
  unfold pullback
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR) ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem pullback_eq_spanIn_singleton (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} {R S : Subalgebra k K} {p : K}
    (hR : R ∈ X) (hJ : J R = spanIn R {p}) (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR : Dominates S R) : pullback X J S = spanIn S {p} := by
  rw [L.idls.pull_at hX hR hS hSR, hJ, spanIn_spanIn_of_le hSR.1]

theorem mem_pullback_of_dominates {X : BirationalSpace k K} {J : IdealSheaf k K} {R S : Subalgebra k K} (hR : R ∈ X) (hSR : Dominates S R) {f : K}
    (hf : f ∈ J R) : f ∈ pullback X J S :=
  Submodule.subset_span ⟨R, hR, hSR, hf⟩

theorem mem_monomials_of_dominates (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {R₀ R S : Subalgebra k K} {p m : K}
    (hR₀ : R₀ ∈ X) (hπ : π R₀ = spanIn R₀ {p}) (hR : BirationalSubalgebras.IsLocalSubalgebra R) (hRR₀ : Dominates R R₀) (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hSR : Dominates S R) (hm : m ∈ monomials (pullback X π) R) : m ∈ monomials (pullback X π) S := by
  have hpR : p ∈ pullback X π R := by
    rw [pullback_eq_spanIn_singleton L hX hR₀ hπ hR hRR₀]
    exact Submodule.subset_span rfl
  obtain ⟨hpRR, n, hn⟩ := hm.2.2 hpR
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  exact mem_monomials_of_mem_radicalIn (pullback_eq_spanIn_singleton L hX hR₀ hπ hS (dominates_trans hSR hRR₀)) (hSR.1 hm.1) hm.2.1
    ⟨hSR.1 hpRR, n, mem_spanIn_singleton_iff.2 ⟨r, hSR.1 hr, e⟩⟩

theorem toFun_pos_of_mem_monomials (L : CommutativeAlgebraHypotheses k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} (hpp : BoundaryIdealPrincipal F) {x R₀ : Subalgebra k K} {m : K}
    (hR₀ : R₀ ∈ F.X) (hxR₀ : Dominates x R₀) (hm : m ∈ monomials (pullback F.X F.π) x) {w : SeminormPoint k K} (hw : w ∈ F.tube {x}) :
    0 < w.v m := by
  obtain ⟨hwX, h1, x', hx', hc⟩ := hw
  rw [Set.mem_singleton_iff] at hx'
  subst hx'
  obtain ⟨p, hp⟩ := hpp R₀ hR₀
  have hle : R₀ ≤ w.R := hxR₀.1.trans hc.1
  have e := L.idls.gen F.var F.idl hR₀ hwX hle
  rw [hp, spanIn_spanIn_of_le hle] at e
  rw [e, mem_spanIn_singleton_iff] at h1
  obtain ⟨r, hr, e1⟩ := h1
  have hpx : p ∈ pullback F.X F.π x' := mem_pullback_of_dominates hR₀ hxR₀ (by rw [hp]; exact Submodule.subset_span rfl)
  obtain ⟨-, n, hn⟩ := hm.2.2 hpx
  obtain ⟨s, hs, e2⟩ := mem_spanIn_singleton_iff.1 hn
  have hmw : m ∈ w.R := hc.1 hm.1
  have hu : IsUnitIn w.R m := by
    refine ⟨hmw, hm.2.1, ?_⟩
    have : m⁻¹ = r ^ n * s := by
      have h1' : (1 : K) = r ^ n * s * m := by rw [mul_assoc, ← e2, ← mul_pow, ← e1, one_pow]
      field_simp [hm.2.1]
      linear_combination h1'
    rw [this]
    exact mul_mem (pow_mem hr n) (hc.1 hs)
  rcases (w.nonneg m).lt_or_eq with h | h
  · exact h
  · exact absurd ((w.supp m hmw).1 h.symm) (not_not.2 hu)
end

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end MonomialsRadical

section GeneratedByMonomials

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

def IsGeneratedBy (X : BirationalSpace k K) (J : IdealSheaf k K) (S : Subalgebra k K) (T : Set K) : Prop := pullback X J S = spanIn S T

def IsGeneratedByMonomials (X : BirationalSpace k K) (π J : IdealSheaf k K) (S : Subalgebra k K) (T : Set K) : Prop :=
  T ⊆ monomials (pullback X π) S ∧ IsGeneratedBy X J S T

theorem spanIn_mul_spanIn {S : Subalgebra k K} (T₁ T₂ : Set K) :
    spanIn S {f | ∃ a ∈ spanIn S T₁, ∃ b ∈ spanIn S T₂, f = a * b} = spanIn S (T₁ * T₂) := by
  unfold spanIn
  rw [← Submodule.span_mul_span, Submodule.mul_eq_span_mul_set]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem spanIn_union_spanIn {S : Subalgebra k K} (T₁ T₂ : Set K) :
    spanIn S (spanIn S T₁ ∪ spanIn S T₂) = spanIn S (T₁ ∪ T₂) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem isGeneratedBy_mulIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {S : Subalgebra k K} (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedBy X I S T₁) (h₂ : IsGeneratedBy X J S T₂) :
    IsGeneratedBy X (mulIdeal I J) S (T₁ * T₂) := by
  unfold IsGeneratedBy at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := J)).1]
  unfold mulIdeal
  rw [h₁, h₂, spanIn_mul_spanIn]

theorem isGeneratedBy_addIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {S : Subalgebra k K} (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedBy X I S T₁) (h₂ : IsGeneratedBy X J S T₂) :
    IsGeneratedBy X (addIdeal I J) S (T₁ ∪ T₂) := by
  unfold IsGeneratedBy at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := J)).2.1]
  unfold addIdeal
  rw [h₁, h₂, spanIn_union_spanIn]

theorem isGeneratedBy_powIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {S : Subalgebra k K} (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hb : ∃ R ∈ X, Dominates S R) {I : IdealSheaf k K} {m : K} (h : IsGeneratedBy X I S {m}) (n : ℕ) :
    IsGeneratedBy X (powIdeal I n) S {m ^ n} := by
  unfold IsGeneratedBy at *
  rw [(L.idls.pull_ops hX hS hb (I := I) (J := I)).2.2 n]
  unfold powIdeal spanIn
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem isGeneratedByMonomials_mulIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {S : Subalgebra k K}
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedByMonomials X π I S T₁)
    (h₂ : IsGeneratedByMonomials X π J S T₂) : IsGeneratedByMonomials X π (mulIdeal I J) S (T₁ * T₂) := by
  refine ⟨?_, isGeneratedBy_mulIdeal L hX hS hb h₁.2 h₂.2⟩
  intro f hf
  obtain ⟨a, ha, b, hb', rfl⟩ := Set.mem_mul.1 hf
  exact mul_mem_monomials (h₁.1 ha) (h₂.1 hb')

theorem isGeneratedByMonomials_addIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {S : Subalgebra k K}
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I J : IdealSheaf k K} {T₁ T₂ : Set K} (h₁ : IsGeneratedByMonomials X π I S T₁)
    (h₂ : IsGeneratedByMonomials X π J S T₂) : IsGeneratedByMonomials X π (addIdeal I J) S (T₁ ∪ T₂) :=
  ⟨Set.union_subset h₁.1 h₂.1, isGeneratedBy_addIdeal L hX hS hb h₁.2 h₂.2⟩

theorem isGeneratedByMonomials_powIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K} {S : Subalgebra k K}
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I : IdealSheaf k K} {m : K} (h : IsGeneratedByMonomials X π I S {m}) {n : ℕ}
    (hn : 0 < n) : IsGeneratedByMonomials X π (powIdeal I n) S {m ^ n} :=
  ⟨Set.singleton_subset_iff.2 (pow_mem_monomials (h.1 rfl) n hn), isGeneratedBy_powIdeal L hX hS hb h.2 n⟩

theorem exists_isGeneratedByMonomials_of_isPrincipalAt (C : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {S : Subalgebra k K} (hS : S ∈ normalizedBlowup F.X s) (hp : IsPrincipalAt (pullback F.X J) S) : ∃ m, IsGeneratedByMonomials F.X F.π J S {m} := by
  obtain ⟨m, hm, e, -⟩ := C.cn.pr_mono hs hJ hS hp
  exact ⟨m, Set.singleton_subset_iff.2 hm, e⟩

theorem integralClosureIdeal_spanIn (R : Subalgebra k K) (T : Set K) : integralClosureIdeal R (spanIn R T) = integralClosureIdeal R T := by
  unfold integralClosureIdeal spanIn
  simp only [Submodule.span_eq]

theorem isLogBlowupPoint_of_isGeneratedByMonomials (C : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s s' : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) {R S : Subalgebra k K} (hR : IsCenterOnBlowup F s w R) (hS : IsCenterOnBlowup F s' w S)
    (hd : Dominates S R) {T : Set K} (hT : IsGeneratedByMonomials F.X F.π s' R T) : IsLogBlowupPoint (pullback F.X F.π) R S :=
  C.lb.mono hs hs' hw hR hS hd hT.1 (by rw [hT.2, integralClosureIdeal_spanIn])

theorem map_mem_monomials_pullbackIdeal (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'}
    (hpp : BoundaryIdealPrincipal F) (hXd : ∀ R' ∈ F'.X, ∃ R ∈ F.X, Dominates R' (R.map i))
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullbackIdeal i F.X F.π R') {x R : Subalgebra k K} (hR : R ∈ F.X) (hx : BirationalSubalgebras.IsLocalSubalgebra x)
    (hxR : Dominates x R) {g : K} (hg : g ∈ monomials (pullback F.X F.π) x) {S R' : Subalgebra k K'} (hR' : R' ∈ F'.X)
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR' : Dominates S R') (hSx : Dominates S (x.map i)) :
    i g ∈ monomials (pullback F'.X F'.π) S := by
  obtain ⟨p, hp⟩ := hpp R hR
  have hpx : pullback F.X F.π x = spanIn x {p} := pullback_eq_spanIn_singleton L F.var hR hp hx hxR
  obtain ⟨R₁, hR₁, hR'd⟩ := hXd R' hR'
  have e1 : pullback F'.X F'.π S = spanIn S {i p} := by
    rw [pullback_congr hπ]
    exact pullback_pullbackIdeal_eq_spanIn_singleton L i F.var F'.var hR hx hxR hpx hR₁ hR' hR'd hS hSR' hSx
  have hxS : ∀ r ∈ x, i r ∈ S := fun r hr => hSx.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  have hp' : p ∈ pullback F.X F.π x := by
    rw [hpx]
    exact Submodule.subset_span rfl
  obtain ⟨hpxx, n, hn⟩ := hg.2.2 hp'
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  refine mem_monomials_of_mem_radicalIn e1 (hxS g hg.1) ((map_ne_zero_iff i i.toRingHom.injective).2 hg.2.1)
    ⟨hxS p hpxx, n, mem_spanIn_singleton_iff.2 ⟨i r, hxS r hr, by rw [← map_pow, e, map_mul]⟩⟩

theorem isGeneratedByMonomials_pullbackIdeal (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'}
    (hpp : BoundaryIdealPrincipal F) (hXd : ∀ R' ∈ F'.X, ∃ R ∈ F.X, Dominates R' (R.map i))
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullbackIdeal i F.X F.π R') {x R : Subalgebra k K} (hR : R ∈ F.X) (hx : BirationalSubalgebras.IsLocalSubalgebra x)
    (hxR : Dominates x R) {J : IdealSheaf k K} {g : K} (hg : IsGeneratedByMonomials F.X F.π J x {g}) {S R' : Subalgebra k K'} (hR' : R' ∈ F'.X)
    (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR' : Dominates S R') (hSx : Dominates S (x.map i)) :
    IsGeneratedByMonomials F'.X F'.π (pullbackIdeal i F.X J) S {i g} := by
  obtain ⟨R₁, hR₁, hR'd⟩ := hXd R' hR'
  exact ⟨Set.singleton_subset_iff.2 (map_mem_monomials_pullbackIdeal L i hpp hXd hπ hR hx hxR (hg.1 rfl) hR' hS hSR' hSx),
    pullback_pullbackIdeal_eq_spanIn_singleton L i F.var F'.var hR hx hxR hg.2 hR₁ hR' hR'd hS hSR' hSx⟩
end

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end GeneratedByMonomials

section IdealNormBallSupBound

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {S : Subalgebra k K'} (hRS : ∀ r ∈ R, i r ∈ S)
    (P : Set K) : spanIn S (i '' spanIn R P) = spanIn S (i '' P) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact map_mem_spanIn_image i hRS hf
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem pullback_pullbackIdeal_mulIdeal (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} {X' : BirationalSpace k K'} (hX : IsNormalSeparatedVariety X)
    (hX' : IsNormalSeparatedVariety X') {R : Subalgebra k K} (hR : R ∈ X) {R' : Subalgebra k K'} (hR' : R' ∈ X')
    (hR'd : Dominates R' (R.map i)) {S : Subalgebra k K'} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR' : Dominates S R') (I J : IdealSheaf k K) :
    pullback X' (pullbackIdeal i X (mulIdeal I J)) S = mulIdeal (pullback X' (pullbackIdeal i X I)) (pullback X' (pullbackIdeal i X J)) S := by
  have hRS : ∀ r ∈ R, i r ∈ S := fun r hr => (dominates_trans hSR' hR'd).1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  rw [pullback_pullbackIdeal_eq_spanIn_image L i hX hX' hR hR' hR'd hS hSR']
  conv_rhs => unfold mulIdeal
  rw [pullback_pullbackIdeal_eq_spanIn_image L i hX hX' hR hR' hR'd hS hSR', pullback_pullbackIdeal_eq_spanIn_image L i hX hX' hR hR' hR'd hS hSR']
  unfold mulIdeal
  rw [spanIn_image_spanIn i hRS, spanIn_mul_spanIn]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨i a, ⟨a, ha, rfl⟩, i b, ⟨b, hb, rfl⟩, (map_mul i a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul i a b⟩

theorem isOpenIn_self (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun _ hR => L.var.pt hX hR⟩

theorem subset_of_isCoherentIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) :
    ∀ R ∈ X, J R ⊆ R := fun R hR => (L.idls.at_pt (isOpenIn_self L hX) hJ hR).1

theorem idealNorm_principalIdeal (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) {w : SeminormPoint k K}
    (hc : w.HasCenterOn R₀) {m : K} (hm : m ∈ R₀) : idealNorm X (principalIdeal m) w = w.v m := by
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal m) hX hR₀ hc (Set.finite_singleton m) (Set.singleton_nonempty m)
    (Set.singleton_subset_iff.2 hm) rfl
  rw [Set.mem_singleton_iff] at hg
  rw [e, hg]

theorem idealNorm_le_of_subset {X : BirationalSpace k K} {I J : IdealSheaf k K} (hJ : ∀ R ∈ X, J R ⊆ R) (h : ∀ R ∈ X, I R ⊆ J R) (w : SeminormPoint k K) :
    idealNorm X I w ≤ idealNorm X J w := by
  unfold idealNorm
  have hb : BddAbove {t | ∃ R ∈ X, w.HasCenterOn R ∧ ∃ f ∈ J R, t = w.v f} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨R, hR, hc, f, hf, rfl⟩
    exact (hc.2 f (hJ R hR hf)).1
  have h0 : 0 ≤ sSup {t | ∃ R ∈ X, w.HasCenterOn R ∧ ∃ f ∈ J R, t = w.v f} :=
    Real.sSup_nonneg (by rintro _ ⟨R, hR, hc, f, hf, rfl⟩; exact w.nonneg f)
  apply Real.sSup_le _ h0
  rintro _ ⟨R, hR, hc, f, hf, rfl⟩
  exact le_csSup hb ⟨R, hR, hc, f, h R hR hf, rfl⟩

theorem ballSup_eq_idealNorm_of_le (C : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenter F s w) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ idealNorm F.X J w) (hr1 : r ≤ 1) :
    ballSup F s J r w = idealNorm F.X J w := by
  obtain ⟨hD0, -, -, hDB, hB1, -, hmax, -⟩ := (C.num K j F s J hs hJ w hw).2 hg
  obtain ⟨hle, n, hn⟩ := hmax r h0 hr1
  apply le_antisymm
  · rw [← hn]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [hD0]
    · calc maxDerivNorm F s J n w * r ^ n ≤ 1 * r ^ 1 := by
            apply mul_le_mul ((hDB n).trans hB1) _ (pow_nonneg h0 n) zero_le_one
            calc r ^ n ≤ r ^ 1 := pow_le_pow_of_le_one h0 hr1 hn0
              _ = r ^ 1 := rfl
        _ ≤ idealNorm F.X J w := by simpa using h1
  · have := hle 0
    simpa [hD0] using this

theorem idealNorm_le_ballSup (C : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenter F s w) {r : ℝ} (h0 : 0 ≤ r) (hr1 : r ≤ 1) :
    idealNorm F.X J w ≤ ballSup F s J r w := by
  obtain ⟨hD0, -, -, -, -, -, hmax, -⟩ := (C.num K j F s J hs hJ w hw).2 hg
  have := (hmax r h0 hr1).1 0
  simpa [hD0] using this
end

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end IdealNormBallSupBound
