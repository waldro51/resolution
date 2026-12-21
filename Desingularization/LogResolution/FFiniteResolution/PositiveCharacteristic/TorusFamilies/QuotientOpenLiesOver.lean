module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallQuotientModel

@[expose] public section

section RelativeSpan

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma subset_spanIn {R : Subalgebra k K} {T : Set K} : T ⊆ spanIn R T :=
  fun _ h => Submodule.subset_span h

lemma spanIn_le {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ spanIn R T') :
    spanIn R T ⊆ spanIn R T' := by
  unfold spanIn at *
  exact Submodule.span_le.mpr h

lemma spanIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : spanIn R T ⊆ spanIn R T' :=
  spanIn_le (h.trans subset_spanIn)

lemma zero_mem_spanIn {R : Subalgebra k K} {T : Set K} : (0 : K) ∈ spanIn R T :=
  Submodule.zero_mem _

lemma add_mem_spanIn {R : Subalgebra k K} {T : Set K} {x y : K} (hx : x ∈ spanIn R T)
    (hy : y ∈ spanIn R T) : x + y ∈ spanIn R T :=
  Submodule.add_mem _ hx hy

lemma mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R T) :
    r * x ∈ spanIn R T := by
  have h : (⟨r, hr⟩ : R) • x ∈ Submodule.span R T := Submodule.smul_mem _ _ hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

lemma spanIn_induction {R : Subalgebra k K} {T : Set K} {p : K → Prop} (h0 : p 0) (hT : ∀ x ∈ T, p x)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ r ∈ R, ∀ x, p x → p (r * x)) {x : K}
    (hx : x ∈ spanIn R T) : p x := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hT x h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hmul r r.2 x hx

lemma spanIn_le_of_subalgebra_le {R S : Subalgebra k K} (hRS : R ≤ S) {T T' : Set K} (h : T ⊆ spanIn S T') :
    spanIn R T ⊆ spanIn S T' := fun _ hx =>
  spanIn_induction zero_mem_spanIn h (fun _ _ => add_mem_spanIn)
    (fun _ hr _ hy => mul_mem_spanIn (hRS hr) hy) hx

lemma spanIn_spanIn {R S : Subalgebra k K} (hRS : R ≤ S) {T : Set K} :
    spanIn S (spanIn R T) = spanIn S T := by
  apply Set.Subset.antisymm
  · exact spanIn_le (spanIn_le_of_subalgebra_le hRS subset_spanIn)
  · exact spanIn_mono subset_spanIn

lemma spanIn_union_le {R : Subalgebra k K} {T T' U : Set K} (h : T ⊆ spanIn R U) (h' : T' ⊆ spanIn R U) :
    spanIn R (T ∪ T') ⊆ spanIn R U :=
  spanIn_le (Set.union_subset h h')

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens

end RelativeSpan

section Domination

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma dominates_trans {R S T : Subalgebra k K} (h1 : Dominates R S) (h2 : Dominates S T) : Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma isUnitIn_one {R : Subalgebra k K} : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

lemma mem_spanIn_of_dominates (hB : SubalgebraSpecProperties k) {R₀ S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) {t : K} (ht : t ≠ 0)
    {T : Set K} (hT : T ⊆ spanIn R₀ {t}) (htS : t ∈ spanIn S T) : t ∈ spanIn R₀ T := by
  have hq : ∀ x ∈ T, x / t ∈ R₀ := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp (hT hx)
    rwa [mul_div_cancel_right₀ r ht]
  by_cases hex : ∃ x ∈ T, IsUnitIn S (x / t)
  · obtain ⟨x, hx, hu⟩ := hex
    have hu0 : IsUnitIn R₀ (x / t) := by
      by_contra hn
      exact (hd.2 ⟨hq x hx, hn⟩).2 hu
    have hx0 : x ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_div])
    have : t = (x / t)⁻¹ * x := by field_simp
    rw [this]
    exact mul_mem_spanIn hu0.2.2 (subset_spanIn hx)
  · push_neg at hex
    exfalso
    have hN := hB.nonU_add hS
    have key : ∀ y ∈ spanIn S T, y / t ∈ nonUnitsIn S := by
      intro y hy
      refine spanIn_induction (p := fun y => y / t ∈ nonUnitsIn S) ?_ ?_ ?_ ?_ hy
      · rw [zero_div]; exact ⟨S.zero_mem, fun h => h.2.1 rfl⟩
      · intro x hx; exact ⟨hd.1 (hq x hx), hex x hx⟩
      · intro x y hx hy
        rw [add_div, ← hN]
        exact add_mem_spanIn (subset_spanIn hx) (subset_spanIn hy)
      · intro r hr x hx
        rw [mul_div_assoc, ← hN]
        exact mul_mem_spanIn hr (subset_spanIn hx)
    have := key t htS
    rw [div_self ht] at this
    exact this.2 isUnitIn_one

lemma spanIn_subset_of_dominates (hB : SubalgebraSpecProperties k) {R₀ S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) {a c : Set K}
    (hp : ∃ t, spanIn R₀ (a ∪ c) = spanIn R₀ {t}) (hSc : spanIn S c ⊆ spanIn S a) :
    spanIn R₀ c ⊆ spanIn R₀ a := by
  obtain ⟨t, ht⟩ := hp
  have hc : spanIn R₀ c ⊆ spanIn R₀ {t} := ht ▸ spanIn_mono Set.subset_union_right
  by_cases h0 : t = 0
  · intro x hx
    obtain ⟨r, _, rfl⟩ := mem_spanIn_singleton.mp (hc hx)
    rw [h0, mul_zero]; exact zero_mem_spanIn
  · have ha : a ⊆ spanIn R₀ {t} := ht ▸ (subset_spanIn.trans (spanIn_mono Set.subset_union_left))
    have htm : t ∈ spanIn R₀ (a ∪ c) := by rw [ht]; exact subset_spanIn rfl
    have htS : t ∈ spanIn S a := by
      refine spanIn_le_of_subalgebra_le hd.1 ?_ htm
      exact Set.union_subset subset_spanIn (subset_spanIn.trans hSc)
    have := mem_spanIn_of_dominates hB hS hd h0 ha htS
    exact hc.trans (spanIn_le (Set.singleton_subset_iff.mpr this))

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} : IsUnitIn (R'.comap i) x ↔ IsUnitIn R' (i x) := by
  unfold IsUnitIn; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact h (i x) hx

lemma isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsNormal R') : IsNormal (R'.comap i) := by
  intro x hx
  let φ : (R'.comap i) →+* R' :=
    (i.toRingHom.comp (R'.comap i).val.toRingHom).codRestrict R' (fun y => y.2)
  have hφ : (algebraMap R' K').comp φ = i.toRingHom.comp (algebraMap (R'.comap i) K) := by
    ext y; rfl
  have := IsIntegral.map_of_comp_eq φ i.toRingHom hφ hx
  exact h _ this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens

end Domination

section StableQuotientIdeals

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isStableIdeal_congr {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W : BirationalSpace k K} {J J' : IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) (hs : c.IsStableIdeal W J) : c.IsStableIdeal W J' := by
  obtain ⟨⟨hI, hG, hC⟩, hm⟩ := hs
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro A hA hsub
    obtain ⟨S, h1, h2, h3, h4⟩ := hI A hA hsub
    exact ⟨S, h1, h2, h3, fun R hR => (h R (hsub hR)).symm.trans (h4 R hR)⟩
  · intro A hA hGA hsub
    obtain ⟨S, h1, h2, h4⟩ := hG A hA hGA hsub
    exact ⟨S, h1, h2, fun R hR => (h R (hsub hR)).symm.trans (h4 R hR)⟩
  · intro R hR
    rw [← h R hR]
    exact hC R hR
  · intro m hm' R hR p hp f hf
    rw [← h R hR] at hf ⊢
    exact hm m hm' R hR p hp f hf
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma isStable_boundaryIdeal (hSO : StableUnderIdealOps k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) : A.IsStable A.boundaryIdeal :=
  isStableIdeal_congr A.c (fun _ hR => (hI.pull_self A.F.var A.F.idl hR).symm) (hSO A.K A.j A.F A.c).1

lemma isStable_quotientCenterIdeal (hSO : StableUnderIdealOps k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) (N M : ℕ) (a b : IdealSheaf k A.K)
    (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (quotientCenterIdeal A N M a b) := by
  have hops := (hSO A.K A.j A.F A.c).2
  have hπ := isStable_boundaryIdeal hSO hI A
  have hpow := (hops _ _ hπ hπ).2.2 (N * M)
  have hmb := (hops _ _ hpow hb).2.1
  have h2 := (hops _ _ ha hmb).1
  have h1 := (hops _ _ ha hb).1
  exact (hops _ _ h1 h2).2.1

lemma isOpenIn_quotientOpen (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (A : LocalizedFrame k) (N M : ℕ) (a b : IdealSheaf k A.K)
    (ha : A.IsStable a) (hb : A.IsStable b) (hs : A.IsStable (quotientCenterIdeal A N M a b)) :
    IsOpenIn (quotientOpen A N M a b) (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) := by
  have hW := hN.var A.F.var hs.1.1
  have hWW : IsOpenIn (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) :=
    ⟨subset_rfl, fun R hR => hV.pt hW.1 hR⟩
  have hov := hW.2.1.1
  have hpa := (hI.pull_idl A.F.var hWW hov ha.1.1).1
  have hpb := (hI.pull_idl A.F.var hWW hov hb.1.1).1
  have hpπ := (hI.pull_idl A.F.var hWW hov A.F.idl).1
  have hpow := (hI.ops hpπ hpπ).2.2.1 (N * M)
  have hmul := (hI.ops hpow hpb).1
  have o1 := (hI.le_open hWW hpa hpb).1
  have o2 := (hI.le_open hWW hmul hpa).1
  have := hV.inter o1 o2
  convert this using 1
  ext R
  simp only [quotientOpen, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_setOf_eq]
  tauto

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens

end StableQuotientIdeals

section ProductGeneratorSpans

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def spanProductGenerators (R : Subalgebra k K) (T₁ T₂ : Set K) : Set K :=
  {x | ∃ y ∈ spanIn R T₁, ∃ z ∈ spanIn R T₂, x = y * z}

lemma spanIn_spanProductGenerators {R S : Subalgebra k K} (hRS : R ≤ S) (T₁ T₂ : Set K) :
    spanIn S (spanIn R (spanProductGenerators R T₁ T₂)) =
      ((Submodule.span S T₁ * Submodule.span S T₂ : Submodule S K) : Set K) := by
  rw [spanIn_spanIn hRS, Submodule.span_mul_span]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    rw [← Submodule.span_mul_span]
    exact Submodule.mul_mem_mul (spanIn_le_of_subalgebra_le hRS subset_spanIn hy) (spanIn_le_of_subalgebra_le hRS subset_spanIn hz)
  · rw [Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    exact Submodule.subset_span ⟨y, subset_spanIn hy, z, subset_spanIn hz, rfl⟩

lemma span_singleton_mul_span_singleton {S : Subalgebra k K} (g f : K) :
    (Submodule.span S {g} * Submodule.span S {f} : Submodule S K) = Submodule.span S {g * f} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

lemma spanIn_eq_iff_span_eq {S : Subalgebra k K} {T T' : Set K} :
    spanIn S T = spanIn S T' ↔ Submodule.span S T = Submodule.span S T' := by
  unfold spanIn
  exact SetLike.coe_set_eq

lemma le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma le_normalization (C : Subalgebra k K) : C ≤ GlobalPresentations.normalization C := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral C x from isIntegral_algebraMap (x := (⟨x, hx⟩ : C)))

lemma mem_of_mem_spec_normalization_adjoin {T : Set K} {R : Subalgebra k K} (h : R ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k T)))
    {x : K} (hx : x ∈ T) : x ∈ R :=
  le_of_mem_spec h (le_normalization _ (Algebra.subset_adjoin hx))

lemma apply_mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← i.toRingHom.injective he]
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : IsUnitIn (R.map i) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn
  rw [← map_inv₀, apply_mem_map_iff, apply_mem_map_iff, map_ne_zero]

lemma dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates R' (R.map i)) : Dominates (R'.comap i) R := by
  refine ⟨fun x hx => id (h.1 ((apply_mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have : i x ∈ nonUnitsIn R' := h.2 ⟨(apply_mem_map_iff i).mpr hx, fun h' => hu ((isUnitIn_map_iff i).mp h')⟩
  exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mp h')⟩

lemma div_pow_mem_of_mem_pow (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hle : R.map i ≤ R')
    {P : Submodule R K} {μ : K'} (hP : ∀ p ∈ P, i p / μ ∈ R') :
    ∀ m : ℕ, ∀ x ∈ P ^ m, i x / μ ^ m ∈ R' := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [pow_zero, div_one]
    exact hle ((apply_mem_map_iff i).mpr y.2)
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      rw [map_mul, pow_succ, ← div_mul_div_comm]
      exact R'.mul_mem (ih y hy) (hP z hz)
    · intro y z hy hz
      rw [map_add, add_div]
      exact R'.add_mem hy hz

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens

end ProductGeneratorSpans

section CubeDomination

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
lemma mul_mem_spanIn_pow_mul {R R₀ : Subalgebra k K} (hle : R ≤ R₀) {P B : Set K} {n : ℕ} {p q : K}
    (hp : p ∈ (Submodule.span R₀ (spanIn R₀ P) ^ n : Submodule R₀ K)) (hq : q ∈ spanIn R₀ B) :
    p * q ∈ spanIn R₀ (spanIn R {x | ∃ a ∈ ((Submodule.span R P ^ n : Submodule R K) : Set K),
      ∃ b ∈ B, x = a * b}) := by
  unfold spanIn at hp
  rw [Submodule.span_eq, Submodule.span_pow] at hp
  have h1 : p * q ∈ Submodule.span R₀ (P ^ n) * Submodule.span R₀ B :=
    Submodule.mul_mem_mul hp hq
  rw [Submodule.span_mul_span] at h1
  refine spanIn_le (T := P ^ n * B) ?_ h1
  rintro x ⟨y, hy, z, hz, rfl⟩
  refine subset_spanIn (subset_spanIn ⟨y, ?_, z, hz, rfl⟩)
  rw [SetLike.mem_coe, Submodule.span_pow]
  exact Submodule.subset_span hy
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_dominated_of_isCubeOneVariable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeOneVariable A B i μ N)
    {Ξ : IdealSheaf k B.K} {R' : Subalgebra k B.K} (hR' : R' ∈ normalizedBlowup B.space Ξ) :
    ∃ R ∈ A.space, Dominates R' (R.map i) ∧ μ ∈ R' ∧ (∀ p ∈ powIdeal A.F.π N R, i p / μ ∈ R') ∧
      ∃ C, R' ∈ spec C := by
  obtain ⟨R1, hR1, j, _, _, C, _, hR'C, hd⟩ := hR'
  have h1 : R1 ∈ B.F.X := hR1
  rw [hc.X_eq] at h1
  obtain ⟨R, hR, hd1, hs⟩ := h1
  refine ⟨R, hR, dominates_trans hd hd1, hd.1 (mem_of_mem_spec_normalization_adjoin hs (Or.inl (Or.inr ⟨(), rfl⟩))),
    fun p hp => hd.1 (mem_of_mem_spec_normalization_adjoin hs (Or.inr (Set.mem_iUnion.mpr ⟨(), p, hp, rfl⟩))),
    C, hR'C⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens

end CubeDomination

section QuotientOpenDomination

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_quotientOpen_dominated_of_isUnitIn (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K}
    {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K} (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M)
    (hΞ : B.IsStable Ξ) (hs : A.IsStable (quotientCenterIdeal A N M a b)) {R' : Subalgebra k B.K} (hR' : R' ∈ normalizedBlowup B.space Ξ)
    {f g : A.K} (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hu : IsUnitIn R' (μ ^ M * i g / i f))
    (hpa : pullback A.space a (R'.comap i) = spanIn (R'.comap i) {f})
    (hpb : pullback A.space b (R'.comap i) = spanIn (R'.comap i) {g}) :
    ∃ R₀ ∈ quotientOpen A N M a b, Dominates (R'.comap i) R₀ := by
  obtain ⟨R, hRX, hdR, hμ, hpμ, C, hR'C⟩ := exists_dominated_of_isCubeOneVariable hc hR'
  have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.mp hR'C).1
  have hvarB := (hN.var B.F.var hΞ.1.1).1
  obtain ⟨A', hA', hR'A', -⟩ := hV.pt hvarB hR'
  have hR'n : IsNormal R' := (hB.pt ⟨A', hA', hR'A'⟩).2.1
  have hql : IsLocalSubalgebra (R'.comap i) := isLocalSubalgebra_comap i hR'loc
  have hqn : IsNormal (R'.comap i) := isNormal_comap i hR'n
  have hdq : Dominates (R'.comap i) R := dominates_comap i hdR
  have hμ0 : μ ≠ 0 := by
    intro h0
    apply hu.2.1
    rw [h0, zero_pow hM.ne', zero_mul, zero_div]
  have hμM : μ ^ M ≠ 0 := pow_ne_zero _ hμ0
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf0
  have hig : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have hfg : f / g ∈ R'.comap i := by
    show i (f / g) ∈ R'
    have e : i (f / g) = μ ^ M * (μ ^ M * i g / i f)⁻¹ := by
      rw [map_div₀]; field_simp
    rw [e]
    exact R'.mul_mem (R'.pow_mem hμ M) hu.2.2
  have hπR : A.boundaryIdeal R = A.F.π R := hI.pull_self A.F.var A.F.idl hRX
  have hpx : ∀ x ∈ powIdeal A.boundaryIdeal (N * M) R, i x / μ ^ M ∈ R' := by
    intro x hx
    have hx' : x ∈ (Submodule.span R (A.F.π R) ^ N) ^ M := by
      rw [← pow_mul]; unfold powIdeal at hx; rw [hπR] at hx; exact hx
    exact div_pow_mem_of_mem_pow i hdR.1 (P := Submodule.span R (A.F.π R) ^ N) (fun p hp => hpμ p hp) M x hx'
  have hpg : ∀ x ∈ powIdeal A.boundaryIdeal (N * M) R, x * g / f ∈ R'.comap i := by
    intro x hx
    show i (x * g / f) ∈ R'
    have e : i (x * g / f) = (i x / μ ^ M) * (μ ^ M * i g / i f) := by
      simp only [map_div₀, map_mul]; field_simp
    rw [e]
    exact R'.mul_mem (hpx x hx) hu.1
  have hpaR : pullback A.space a (R'.comap i) = spanIn (R'.comap i) (a R) :=
    hI.pull_at A.F.var hRX hql hdq
  have hpbR : pullback A.space b (R'.comap i) = spanIn (R'.comap i) (b R) :=
    hI.pull_at A.F.var hRX hql hdq
  have hAq : spanIn (R'.comap i) (a R) = spanIn (R'.comap i) {f} := hpaR.symm.trans hpa
  have hBq : spanIn (R'.comap i) (b R) = spanIn (R'.comap i) {g} := hpbR.symm.trans hpb
  set c := mulIdeal (powIdeal A.boundaryIdeal (N * M)) b with hc_def
  have hf_in_g : f ∈ spanIn (R'.comap i) {g} :=
    mem_spanIn_singleton.mpr ⟨f / g, hfg, (div_mul_cancel₀ f hg0).symm⟩
  have K1 : spanIn (R'.comap i) (a R) ⊆ spanIn (R'.comap i) (b R) := by
    rw [hAq, hBq]
    exact spanIn_le (Set.singleton_subset_iff.mpr hf_in_g)
  have K2 : spanIn (R'.comap i) (c R) ⊆ spanIn (R'.comap i) (a R) := by
    rw [hAq]
    refine spanIn_le (spanIn_le_of_subalgebra_le hdq.1 ?_)
    rintro x ⟨p, hp, q, hq, rfl⟩
    have hq' : q ∈ spanIn (R'.comap i) {g} := hBq ▸ subset_spanIn hq
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hq'
    refine mem_spanIn_singleton.mpr ⟨r * (p * g / f), (R'.comap i).mul_mem hr (hpg p hp), ?_⟩
    field_simp
  have hT1 : spanIn (R'.comap i) (a R ∪ b R) = spanIn (R'.comap i) {g} := by
    rw [← hBq]
    apply Set.Subset.antisymm
    · exact spanIn_union_le (subset_spanIn.trans K1) subset_spanIn
    · exact spanIn_mono Set.subset_union_right
  have hT2 : spanIn (R'.comap i) (a R ∪ c R) = spanIn (R'.comap i) {f} := by
    rw [← hAq]
    apply Set.Subset.antisymm
    · exact spanIn_union_le subset_spanIn (subset_spanIn.trans K2)
    · exact spanIn_mono Set.subset_union_left
  have hs0R : quotientCenterIdeal A N M a b R = spanIn R (spanProductGenerators R (a R ∪ b R) (a R ∪ c R)) := rfl
  have hsq : spanIn (R'.comap i) (quotientCenterIdeal A N M a b R) = spanIn (R'.comap i) {g * f} := by
    rw [hs0R, spanIn_spanProductGenerators hdq.1, spanIn_eq_iff_span_eq.mp hT1, spanIn_eq_iff_span_eq.mp hT2,
      span_singleton_mul_span_singleton]
    rfl
  obtain ⟨R₀, hR₀, hdq0⟩ := hN.up A.F.var hs.1.1 hRX hql hqn hdq ⟨g * f, hsq⟩
  obtain ⟨R00, hR00, _, _, _, C0, _, hR0C, hd00⟩ := id hR₀
  have hl0 : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hR0C).1
  have hRR : R00 = R := hV.dom_eq A.F.var hR00 hRX hql (dominates_trans hdq0 hd00) hdq
  subst hRR
  have hpa0 : pullback A.space a R₀ = spanIn R₀ (a R00) := hI.pull_at A.F.var hRX hl0 hd00
  have hpb0 : pullback A.space b R₀ = spanIn R₀ (b R00) := hI.pull_at A.F.var hRX hl0 hd00
  have hpπ0 : A.boundaryIdeal R₀ = spanIn R₀ (A.F.π R00) := hI.pull_at A.F.var hRX hl0 hd00
  have hps0 : pullback A.space (quotientCenterIdeal A N M a b) R₀ = spanIn R₀ (quotientCenterIdeal A N M a b R00) :=
    hI.pull_at A.F.var hRX hl0 hd00
  obtain ⟨h, hh⟩ := (hN.var A.F.var hs.1.1).2.2.1 R₀ hR₀
  rw [hps0] at hh
  have hh0 : h ≠ 0 := by
    intro h0
    have e : spanIn (R'.comap i) {g * f} = spanIn (R'.comap i) {h} := by
      rw [← hsq, ← spanIn_spanIn hdq0.1, hh, spanIn_spanIn hdq0.1]
    have hmem : g * f ∈ spanIn (R'.comap i) {h} := e ▸ subset_spanIn rfl
    obtain ⟨r, _, hr⟩ := mem_spanIn_singleton.mp hmem
    rw [h0, mul_zero] at hr
    exact mul_ne_zero hg0 hf0 hr
  have hprod : Submodule.span R₀ (a R00 ∪ b R00) * Submodule.span R₀ (a R00 ∪ c R00) =
      Submodule.span R₀ {h} := by
    have := hh
    rw [hs0R, spanIn_spanProductGenerators hd00.1] at this
    exact SetLike.coe_injective this
  obtain ⟨t1, -, ht1⟩ := hB.princ_factor hl0 hh0 hprod
  obtain ⟨t2, -, ht2⟩ := hB.princ_factor hl0 hh0 ((mul_comm _ _).trans hprod)
  have hP1 : ∃ t, spanIn R₀ (b R00 ∪ a R00) = spanIn R₀ {t} :=
    ⟨t1, by rw [Set.union_comm]; exact spanIn_eq_iff_span_eq.mpr ht1⟩
  have hP2 : ∃ t, spanIn R₀ (a R00 ∪ c R00) = spanIn R₀ {t} :=
    ⟨t2, spanIn_eq_iff_span_eq.mpr ht2⟩
  have E1 := spanIn_subset_of_dominates hB hql hdq0 hP1 K1
  have E2 := spanIn_subset_of_dominates hB hql hdq0 hP2 K2
  refine ⟨R₀, ⟨hR₀, ?_, ?_⟩, hdq0⟩
  · rw [hpa0, hpb0]
    exact E1
  · rw [hpa0]
    refine Set.Subset.trans ?_ E2
    apply spanIn_le
    rintro x ⟨p, hp, q, hq, rfl⟩
    rw [hpb0] at hq
    unfold powIdeal at hp
    rw [hpπ0] at hp
    have hcR : c R00 = spanIn R00 {x | ∃ a ∈ ((Submodule.span R00 (A.F.π R00) ^ (N * M) :
        Submodule R00 A.K) : Set A.K), ∃ b' ∈ b R00, x = a * b'} := by
      rw [hc_def]; unfold mulIdeal powIdeal; rw [hπR]
    rw [hcR]
    exact mul_mem_spanIn_pow_mul hd00.1 hp hq

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens

end QuotientOpenDomination

section QuotientOpenLiesOver

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem quotientOpenLiesOver (hWP : WallIdealsPrincipal k) (hSO : CubeVariables.ResolutionPredicates.StableUnderIdealOps k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k)
    (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) : QuotientOpenLiesOver k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  have hs := QuotientOpens.isStable_quotientCenterIdeal hSO hI A N M a b ha hb
  refine ⟨hs, QuotientOpens.isOpenIn_quotientOpen hI hV hN A N M a b ha hb hs, ?_⟩
  intro R' hR'
  obtain ⟨f, g, hf0, hg0, -, -, hu, hpa, hpb⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  exact QuotientOpens.exists_quotientOpen_dominated_of_isUnitIn hB hI hV hN hc hM hΞ hs hR'.1 hf0 hg0 hu hpa hpb

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end QuotientOpenLiesOver
