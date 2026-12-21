module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions

@[expose] public section

section SpanInIdealOperations

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff_exists_coe_mul {R : Subalgebra k K} {m z : K} : z ∈ spanIn R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {f g : K} : g ∈ spanIn R {f} ↔ ∃ r ∈ R, g = r * f := by
  rw [mem_spanIn_singleton_iff_exists_coe_mul]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_spanIn_of_mem {R : Subalgebra k K} {G : Set K} {x : K} (hx : x ∈ G) : x ∈ spanIn R G :=
  subset_span hx

theorem mem_spanIn_singleton_self (R : Subalgebra k K) (x : K) : x ∈ spanIn R {x} := mem_spanIn_of_mem rfl

theorem spanIn_subset_spanIn_of_subset {S : Subalgebra k K} {G T : Set K} (h : G ⊆ spanIn S T) : spanIn S G ⊆ spanIn S T := by
  unfold spanIn at *; exact SetLike.coe_subset_coe.2 (span_le.2 h)

theorem spanIn_mono {S : Subalgebra k K} {G T : Set K} (h : G ⊆ T) : spanIn S G ⊆ spanIn S T :=
  spanIn_subset_spanIn_of_subset (fun _ hx => mem_spanIn_of_mem (h hx))

theorem spanIn_subset_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : spanIn R S ⊆ spanIn ξ S := by
  intro x hx
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : (r • a : K) = ((⟨r, h r.2⟩ : ξ) • a) := rfl
    rw [this]; exact Submodule.smul_mem _ _ ha

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (G : Set K) : spanIn S (spanIn R G) = spanIn S G :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_subset (spanIn_subset_of_le h)) (spanIn_mono (fun _ hx => mem_spanIn_of_mem hx))

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [this]; exact R.mul_mem a.2 hx

theorem spanIn_one {R : Subalgebra k K} : spanIn R {1} = (R : Set K) := by
  apply Set.Subset.antisymm (spanIn_subset_of_subset (by simpa using R.one_mem))
  intro x hx; exact mem_spanIn_singleton_iff.2 ⟨x, hx, (mul_one x).symm⟩

theorem spanIn_coe_of_le {R S : Subalgebra k K} (h : R ≤ S) : spanIn S (R : Set K) = (S : Set K) := by
  apply Set.Subset.antisymm (spanIn_subset_of_subset (fun x hx => h hx))
  rw [← spanIn_one]
  exact spanIn_mono (by simpa using R.one_mem)

theorem radicalIn_subset_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : radicalIn R S ⊆ radicalIn ξ S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_of_le h hn⟩

theorem add_mem_radicalIn {R : Subalgebra k K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radicalIn R {m}) (hy : y ∈ radicalIn R {m}) :
    x + y ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ spanIn R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff_exists_coe_mul.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_spanIn_singleton_iff_exists_coe_mul.2 ⟨r, ?_⟩⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem mul_mem_radicalIn {R : Subalgebra k K} {m x : K} (r : R) (hx : x ∈ radicalIn R {m}) : (r : K) * x ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff_exists_coe_mul.1 ha
  refine mem_spanIn_singleton_iff_exists_coe_mul.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]; push_cast; ring

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [spanIn]⟩
  | add a b _ _ ha hb => exact add_mem_radicalIn hm ha hb
  | smul r a _ ha => exact mul_mem_radicalIn r ha

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨-, b, hb⟩ := hm'.2.2 hf
  obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff_exists_coe_mul.1 ha
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff_exists_coe_mul.1 hb
  exact ⟨hfR, a + b, mem_spanIn_singleton_iff_exists_coe_mul.2 ⟨r * s, by rw [pow_add, ← hr, ← hs]; push_cast; ring⟩⟩

theorem pow_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {m : K} (hm : m ∈ monomials π R) (h1 : (1 : K) ∈ monomials π R)
    (n : ℕ) : m ^ n ∈ monomials π R := by
  induction n with
  | zero => simpa using h1
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hm

theorem mulIdeal_apply_eq_spanIn_mul {I J : IdealSheaf k K} {z : Subalgebra k K} {G H : Set K} (hI : I z = spanIn z G) (hJ : J z = spanIn z H) :
    mulIdeal I J z = spanIn z (G * H) := by
  unfold mulIdeal
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hI] at ha; rw [hJ] at hb
    unfold spanIn at *
    rw [← span_mul_span]
    exact mul_mem_mul ha hb
  · apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    apply mem_spanIn_of_mem
    exact ⟨a, by rw [hI]; exact mem_spanIn_of_mem ha, b, by rw [hJ]; exact mem_spanIn_of_mem hb, rfl⟩

theorem addIdeal_apply_eq_spanIn_union {I J : IdealSheaf k K} {z : Subalgebra k K} {G H : Set K} (hI : I z = spanIn z G) (hJ : J z = spanIn z H) :
    addIdeal I J z = spanIn z (G ∪ H) := by
  unfold addIdeal
  rw [hI, hJ]
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro x (hx | hx)
    · exact spanIn_mono Set.subset_union_left hx
    · exact spanIn_mono Set.subset_union_right hx
  · apply spanIn_mono
    rintro x (hx | hx)
    · exact Or.inl (mem_spanIn_of_mem hx)
    · exact Or.inr (mem_spanIn_of_mem hx)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end SpanInIdealOperations

section PrincipalIdealPullback

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K')

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_comap_iff {S : Subalgebra k K'} {f : K} : IsUnitIn (S.comap i) f ↔ IsUnitIn S (i f) := by
  simp only [IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem isLocalSubalgebra_comap {S : Subalgebra k K'} (h : BirationalSubalgebras.IsLocalSubalgebra S) : BirationalSubalgebras.IsLocalSubalgebra (S.comap i) := by
  intro x hx
  rcases h _ hx with a | a
  · exact Or.inl ((isUnitIn_comap_iff i).2 a)
  · exact Or.inr ((isUnitIn_comap_iff i).2 (by simpa using a))

theorem dominates_comap {S : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates S (R.map i)) : Dominates (S.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun x ⟨hx, hn⟩ => ⟨h.1 ⟨x, hx, rfl⟩, fun hu => ?_⟩⟩
  have hm : i x ∈ nonUnitsIn (R.map i) := by
    refine ⟨⟨x, hx, rfl⟩, fun hu' => hn ⟨hx, ?_, ?_⟩⟩
    · exact fun e => hu'.2.1 (by simp [e])
    · obtain ⟨y, hy, e⟩ := hu'.2.2
      rw [← map_inv₀] at e
      rwa [← i.injective e]
  exact (h.2 hm).2 ((isUnitIn_comap_iff i).1 hu)

theorem dominates_map {S : Subalgebra k K} {R : Subalgebra k K} (h : Dominates S R) : Dominates (S.map i) (R.map i) := by
  refine ⟨Subalgebra.map_mono h.1, fun x ⟨⟨y, hy, e⟩, hn⟩ => ?_⟩
  subst e
  refine ⟨⟨y, h.1 hy, rfl⟩, fun hu => hn ⟨⟨y, hy, rfl⟩, hu.2.1, ?_⟩⟩
  obtain ⟨z, hz, e⟩ := hu.2.2
  have hyn : y ∈ nonUnitsIn R := ⟨hy, fun hu' => hn ⟨⟨y, hy, rfl⟩, hu.2.1, ⟨y⁻¹, hu'.2.2, map_inv₀ i y⟩⟩⟩
  exact absurd ⟨h.1 hy, fun e0 => hu.2.1 (by simp [e0]), by rw [← map_inv₀] at e; rw [← i.injective e]; exact hz⟩ (h.2 hyn).2

theorem map_mem_spanIn_image {R : Subalgebra k K} {S : Subalgebra k K'} (h : R.map i ≤ S) {G : Set K} {x : K}
    (hx : x ∈ spanIn R G) : i x ∈ spanIn S (i '' G) := by
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    have hr : i r ∈ S := h ⟨r, r.2, rfl⟩
    have e : i (r • a) = (⟨i r, hr⟩ : S) • i a := by
      show i ((r : K) * a) = i r * i a
      exact map_mul i _ _
    rw [e]; exact smul_mem _ _ ha

theorem spanIn_image_eq_singleton_of_eq {R : Subalgebra k K} {S : Subalgebra k K'} (h : R.map i ≤ S) {G : Set K} {a : K}
    (e : spanIn R G = spanIn R {a}) : spanIn S (i '' G) = spanIn S {i a} := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨g, hg, rfl⟩
    have h1 : g ∈ spanIn R {a} := by rw [← e]; exact mem_spanIn_of_mem hg
    simpa [Set.image_singleton] using map_mem_spanIn_image i h h1
  · apply spanIn_subset_spanIn_of_subset
    rw [Set.singleton_subset_iff]
    have h1 : a ∈ spanIn R G := by rw [e]; exact mem_spanIn_singleton_self R a
    exact map_mem_spanIn_image i h h1

theorem pullbackIdeal_apply_eq_spanIn_image (hv : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R₀} (h₀ : R₀ ∈ X)
    {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) (hd : Dominates z (R₀.map i)) (J : IdealSheaf k K) :
    pullbackIdeal i X J z = spanIn z (i '' J R₀) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, hdR, f, hf, rfl⟩
    have := hv.dom_eq hX hR h₀ (isLocalSubalgebra_comap i hz) (dominates_comap i hdR) (dominates_comap i hd)
    subst this
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, h₀, hd, f, hf, rfl⟩
end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem pullback_principalIdeal {W : BirationalSpace k K} {S R₀ : Subalgebra k K} (h0 : R₀ ∈ W) (hd : Dominates S R₀) (f : K) :
    pullback W (principalIdeal f) S = spanIn S {f} := by
  unfold pullback
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset; rintro g ⟨R, -, hd', hg⟩
    exact spanIn_subset_of_le hd'.1 hg
  · apply spanIn_subset_spanIn_of_subset; rw [Set.singleton_subset_iff]
    exact mem_spanIn_of_mem ⟨R₀, h0, hd, mem_spanIn_singleton_self _ f⟩

theorem one_mem_monomials {π : IdealSheaf k K} {z : Subalgebra k K} (h : π z ⊆ z) : (1 : K) ∈ monomials π z :=
  ⟨z.one_mem, one_ne_zero, fun f hf => ⟨h hf, 1, mem_spanIn_singleton_iff_exists_coe_mul.2 ⟨⟨f, h hf⟩, by simp⟩⟩⟩

theorem principalIdeal_mul (a b : K) : principalIdeal (k := k) (a * b) = mulIdeal (principalIdeal a) (principalIdeal b) := by
  funext R
  rw [mulIdeal_apply_eq_spanIn_mul (G := {a}) (H := {b}) rfl rfl, Set.singleton_mul_singleton]; rfl

theorem principalIdeal_one : principalIdeal (k := k) (1 : K) = fun (R : Subalgebra k K) => (R : Set K) := by
  funext R; exact spanIn_one
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end PrincipalIdealPullback

section StablePrincipalIdeals

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem dominates_refl (R : Subalgebra k A.K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem isLocalSubalgebra_of_mem (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R}
    (h : R ∈ X) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX h
  exact (L.base.spec_iff.1 hA).1

theorem isOpenIn_self (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    IsOpenIn W W := ⟨subset_rfl, fun _ hR => L.var.pt hW hR⟩

theorem apply_subset_of_isCoherentIdeal (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J}
    (hJ : IsCoherentIdeal W J) {R} (h : R ∈ W) : J R ⊆ R :=
  (L.idls.at_pt (isOpenIn_self L hW) hJ h).1

theorem exists_dominates_map_of_isCube (hc : IsCube A B i v N) {R₁} (h₁ : R₁ ∈ B.space) : ∃ R₀ ∈ A.space, Dominates R₁ (R₀.map i) := by
  have h := h₁
  change R₁ ∈ B.F.X at h
  rw [hc.X_eq] at h
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, hd⟩

theorem pullback_pullbackIdeal_eq_spanIn_image (L : CommutativeAlgebraHypotheses k) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hd : Dominates z R₁) {R₀} (h₀ : R₀ ∈ A.space) (hd0 : Dominates z (R₀.map i)) (J : IdealSheaf k A.K) :
    pullback B.space (pullbackIdeal i A.space J) z = spanIn z (i '' J R₀) := by
  obtain ⟨R₀', h₀', d₀'⟩ := exists_dominates_map_of_isCube hc h₁
  rw [L.idls.pull_at B.F.var h₁ hz hd, pullbackIdeal_apply_eq_spanIn_image i L.var A.F.var h₀' (isLocalSubalgebra_of_mem L B.F.var h₁) d₀',
    spanIn_spanIn_of_le hd.1]
  have := L.var.dom_eq A.F.var h₀' h₀ (isLocalSubalgebra_comap i hz) (dominates_comap i (dominates_trans hd d₀')) (dominates_comap i hd0)
  subst this; rfl

theorem boundaryIdeal_eq_spanIn_image_of_isCube (L : CommutativeAlgebraHypotheses k) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hd : Dominates z R₁) {R₀} (h₀ : R₀ ∈ A.space) (hd0 : Dominates z (R₀.map i)) :
    B.boundaryIdeal z = spanIn z (i '' A.F.π R₀) := by
  have e : (B.boundaryIdeal : IdealSheaf k B.K) = pullback B.space (pullbackIdeal i A.space A.F.π) := by
    funext S
    show pullback B.F.X B.F.π S = pullback B.F.X _ S
    unfold pullback; congr 1; ext f
    constructor <;> rintro ⟨R, hR, hd, hf⟩ <;> refine ⟨R, hR, hd, ?_⟩
    · simpa [hc.π_eq R hR] using hf
    · simpa [hc.π_eq R hR] using hf
  rw [e]; exact pullback_pullbackIdeal_eq_spanIn_image L hc hz h₁ hd h₀ hd0 _

theorem boundaryIdeal_subset (L : CommutativeAlgebraHypotheses k) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁} (h₁ : R₁ ∈ B.space)
    (hd : Dominates z R₁) : B.boundaryIdeal z ⊆ z := by
  rw [show B.boundaryIdeal z = spanIn z (B.F.π R₁) from L.idls.pull_at B.F.var h₁ hz hd]
  exact spanIn_subset_of_subset (fun f hf => hd.1 (apply_subset_of_isCoherentIdeal L B.F.var B.F.idl h₁ hf))

theorem map_mem_monomials_of_isCube (L : CommutativeAlgebraHypotheses k) (hc : IsCube A B i v N) {y : Subalgebra k A.K} (hy : BirationalSubalgebras.IsLocalSubalgebra y) {R₀}
    (h₀ : R₀ ∈ A.space) (hy0 : Dominates y R₀) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁} (h₁ : R₁ ∈ B.space)
    (hz1 : Dominates z R₁) (hzy : Dominates z (y.map i)) {a : A.K} (ha : a ∈ monomials A.boundaryIdeal y) : i a ∈ monomials B.boundaryIdeal z := by
  have hd0 : Dominates z (R₀.map i) := dominates_trans hzy (dominates_map i hy0)
  have hia : i a ∈ z := hzy.1 ⟨a, ha.1, rfl⟩
  refine ⟨hia, by simpa using ha.2.1, ?_⟩
  rw [boundaryIdeal_eq_spanIn_image_of_isCube L hc hz h₁ hz1 h₀ hd0]
  apply spanIn_subset_radicalIn hia
  rintro _ ⟨p, hp, rfl⟩
  have hpy : p ∈ A.boundaryIdeal y := by
    show p ∈ pullback A.F.X A.F.π y
    rw [L.idls.pull_at A.F.var h₀ hy hy0]; exact mem_spanIn_of_mem hp
  obtain ⟨hpR, n, hn⟩ := ha.2.2 hpy
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hn
  refine ⟨hzy.1 ⟨p, hpR, rfl⟩, n, mem_spanIn_singleton_iff.2 ⟨i r, hzy.1 ⟨r, hr, rfl⟩, ?_⟩⟩
  rw [← map_pow, e, map_mul]

theorem var_mem_monomials (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hz1 : Dominates z R₁) (a : ι) : v a ∈ monomials B.boundaryIdeal z := by
  have hm := ((Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.1 a).2 R₁ h₁
  refine ⟨hz1.1 hm.1, hm.2.1, ?_⟩
  rw [show B.boundaryIdeal z = spanIn z (B.F.π R₁) from L.idls.pull_at B.F.var h₁ hz hz1]
  exact spanIn_subset_radicalIn (hz1.1 hm.1) (fun f hf => radicalIn_subset_of_le hz1.1 (hm.2.2 hf))

theorem prod_pow_vars_mem_monomials (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCube A B i v N) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z) {R₁}
    (h₁ : R₁ ∈ B.space) (hz1 : Dominates z R₁) (e : ι → ℕ) : (∏ t, v t ^ e t) ∈ monomials B.boundaryIdeal z := by
  have h1 := one_mem_monomials (boundaryIdeal_subset L hz h₁ hz1)
  exact Finset.prod_induction _ (· ∈ monomials B.boundaryIdeal z) (fun _ _ => mul_mem_monomials) h1
    (fun t _ => pow_mem_monomials (var_mem_monomials L Fm hc hz h₁ hz1 t) h1 (e t))

theorem isStable_principalIdeal_mul (C : OrderCalculus k) {a b : B.K} (ha : B.IsStable (principalIdeal a)) (hb : B.IsStable (principalIdeal b)) : B.IsStable (principalIdeal (a * b)) := by
  rw [principalIdeal_mul]; exact ((C.see.st B).2.2 _ _ ha hb).1

theorem isStable_principalIdeal_one (C : OrderCalculus k) : B.IsStable (principalIdeal (1 : B.K)) := by
  rw [principalIdeal_one]; exact (C.see.st B).1

theorem isStable_principalIdeal_pow (C : OrderCalculus k) {a : B.K} (ha : B.IsStable (principalIdeal a)) (n : ℕ) : B.IsStable (principalIdeal (a ^ n)) := by
  induction n with
  | zero => rw [pow_zero]; exact isStable_principalIdeal_one C
  | succ n ih => rw [pow_succ]; exact isStable_principalIdeal_mul C ih ha

theorem isStable_principalIdeal_prod_pow_vars (Fm : FamilyProperties k) (C : OrderCalculus k) (hc : IsCube A B i v N) (e : ι → ℕ) : B.IsStable (principalIdeal (∏ t, v t ^ e t)) :=
  Finset.prod_induction _ (fun x => B.IsStable (principalIdeal x)) (fun _ _ => isStable_principalIdeal_mul C) (isStable_principalIdeal_one C)
    (fun t _ => isStable_principalIdeal_pow C ((Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.1 t).1 (e t))

theorem mem_monomials_of_pullback_eq_spanIn_singleton (L : CommutativeAlgebraHypotheses k) {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {y : Subalgebra k A.K} (hy : BirationalSubalgebras.IsLocalSubalgebra y)
    {R₀} (h₀ : R₀ ∈ A.space) (hy0 : Dominates y R₀) {b : A.K} (hb : pullback A.space J y = spanIn y {b}) (hb0 : b ≠ 0) :
    b ∈ monomials A.boundaryIdeal y := by
  have e := L.idls.pull_at (J := J) A.F.var h₀ hy hy0
  have hby : b ∈ y := by
    have : b ∈ pullback A.space J y := by rw [hb]; exact mem_spanIn_singleton_self y b
    rw [e] at this
    exact spanIn_subset_of_subset (fun f hf => hy0.1 (apply_subset_of_isCoherentIdeal L A.F.var hJ.1 h₀ hf)) this
  refine ⟨hby, hb0, ?_⟩
  show pullback A.F.X A.F.π y ⊆ _
  rw [L.idls.pull_at A.F.var h₀ hy hy0]
  apply spanIn_subset_radicalIn hby
  intro p hp
  have hp' : p ∈ A.boundaryIdeal R₀ := mem_spanIn_of_mem ⟨R₀, h₀, dominates_refl R₀, hp⟩
  obtain ⟨hpR, n, hn⟩ := hJ.2.2 R₀ h₀ hp'
  refine ⟨hy0.1 hpR, n, ?_⟩
  have : p ^ n ∈ pullback A.space J y := by rw [e]; exact spanIn_subset_of_le hy0.1 hn
  rwa [hb] at this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end StablePrincipalIdeals

section StablePairPullback

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

theorem zpow_mul_pow_toNat_comm {K : Type u} [Field K] {x : K} (hx : x ≠ 0) (n n' : ℤ) :
    x ^ n * x ^ (-(n - n')).toNat = x ^ n' * x ^ (n - n').toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 1
  rcases le_total n n' with h | h
  · rw [Int.toNat_of_nonneg (by omega), Int.toNat_eq_zero.2 (by omega)]; push_cast; ring
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ n - n'), Int.toNat_eq_zero.2 (by omega : -(n - n') ≤ 0)]
    push_cast; ring

theorem prod_zpow_mul_prod_pow_toNat_comm {K : Type u} [Field K] {ι : Type} [Fintype ι] {x : ι → K} (hx : ∀ t, x t ≠ 0) (n n' : ι → ℤ) :
    (∏ t, x t ^ n t) * (∏ t, x t ^ (-(n t - n' t)).toNat) = (∏ t, x t ^ n' t) * ∏ t, x t ^ (n t - n' t).toNat := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun t _ => zpow_mul_pow_toNat_comm (hx t) (n t) (n' t))

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem exists_isStable_pullback_eq_spanIn_pair (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hMonomialIsQuotientOfStable : BallFamilies.MonomialIsQuotientOfStable k) (hc : IsCube A B i v N)
    {s : IdealSheaf k A.K} (hs : A.IsStable s) {y : Subalgebra k A.K} (hy : y ∈ normalizedBlowup A.space s) {f f' : B.K}
    (hf : ∃ a ∈ monomials A.boundaryIdeal y, ∃ b ∈ monomials A.boundaryIdeal y, ∃ n : ι → ℤ, f = i a / i b * ∏ t, v t ^ n t)
    (hf' : ∃ a ∈ monomials A.boundaryIdeal y, ∃ b ∈ monomials A.boundaryIdeal y, ∃ n : ι → ℤ, f' = i a / i b * ∏ t, v t ^ n t) :
    ∃ P, B.IsStable P ∧ ∀ z : Subalgebra k B.K, BirationalSubalgebras.IsLocalSubalgebra z → (∃ R ∈ B.space, Dominates z R) → Dominates z (y.map i) →
      ∃ g h, g ∈ monomials B.boundaryIdeal z ∧ h ∈ monomials B.boundaryIdeal z ∧ pullback B.space P z = spanIn z {g, h} ∧
        (∀ r ∈ z, h = r * g → f' / f ∈ z) ∧ (∀ r ∈ z, g = r * h → f / f' ∈ z) := by
  obtain ⟨a, ha, b, hb, n, rfl⟩ := hf
  obtain ⟨a', ha', b', hb', n', rfl⟩ := hf'
  obtain ⟨R₀, h₀, j, -, -, Ay, -, hAy, hy0⟩ := id hy
  have hyl : BirationalSubalgebras.IsLocalSubalgebra y := (L.base.spec_iff.1 hAy).1
  have hm1 := mul_mem_monomials ha hb'
  have hm2 := mul_mem_monomials hb ha'
  obtain ⟨I1, J1, c1, hI1, hJ1, hc1, eI1, eJ1⟩ := hMonomialIsQuotientOfStable A s hs y hy _ hm1
  obtain ⟨I2, J2, c2, hI2, hJ2, hc2, eI2, eJ2⟩ := hMonomialIsQuotientOfStable A s hs y hy _ hm2
  have mc1 := mem_monomials_of_pullback_eq_spanIn_singleton L hJ1.1 hyl h₀ hy0 eJ1 hc1
  have mc2 := mem_monomials_of_pullback_eq_spanIn_singleton L hJ2.1 hyl h₀ hy0 eJ2 hc2
  have popsA := L.idls.pull_ops (I := I1) (J := J2) A.F.var hyl ⟨R₀, h₀, hy0⟩
  have popsA' := L.idls.pull_ops (I := I2) (J := J1) A.F.var hyl ⟨R₀, h₀, hy0⟩
  have eIa : pullback A.space (mulIdeal I1 J2) y = spanIn y {a * b' * c1 * c2} := by
    rw [popsA.1, mulIdeal_apply_eq_spanIn_mul eI1 eJ2, Set.singleton_mul_singleton]
  have eIb : pullback A.space (mulIdeal I2 J1) y = spanIn y {b * a' * c2 * c1} := by
    rw [popsA'.1, mulIdeal_apply_eq_spanIn_mul eI2 eJ1, Set.singleton_mul_singleton]
  have hα : a * b' * c1 * c2 ∈ monomials A.boundaryIdeal y := mul_mem_monomials (mul_mem_monomials hm1 mc1) mc2
  have hβ : b * a' * c2 * c1 ∈ monomials A.boundaryIdeal y := mul_mem_monomials (mul_mem_monomials hm2 mc2) mc1
  have stA := C.see.st A
  have stB := C.see.st B
  have cf := Fm.cubeProperties A B i ι v N hc
  set ep : ι → ℕ := fun t => (n t - n' t).toNat
  set em : ι → ℕ := fun t => (-(n t - n' t)).toNat
  have pIa : B.IsStable (pullbackIdeal i A.space (mulIdeal I1 J2)) := cf.2.2.2.1 _ (stA.2.2 _ _ hI1 hJ2).1
  have pIb : B.IsStable (pullbackIdeal i A.space (mulIdeal I2 J1)) := cf.2.2.2.1 _ (stA.2.2 _ _ hI2 hJ1).1
  refine ⟨addIdeal (mulIdeal (pullbackIdeal i A.space (mulIdeal I1 J2)) (principalIdeal (∏ t, v t ^ ep t)))
    (mulIdeal (pullbackIdeal i A.space (mulIdeal I2 J1)) (principalIdeal (∏ t, v t ^ em t))),
    (stB.2.2 _ _ (stB.2.2 _ _ pIa (isStable_principalIdeal_prod_pow_vars Fm C hc ep)).1 (stB.2.2 _ _ pIb (isStable_principalIdeal_prod_pow_vars Fm C hc em)).1).2.1, ?_⟩
  rintro z hz ⟨R₁, h₁, hz1⟩ hzy
  have hd0 : Dominates z (R₀.map i) := dominates_trans hzy (dominates_map i hy0)
  have pops := fun I J => L.idls.pull_ops (W := B.space) (I := I) (J := J) B.F.var hz ⟨R₁, h₁, hz1⟩
  have e1 : pullback B.space (pullbackIdeal i A.space (mulIdeal I1 J2)) z = spanIn z {i (a * b' * c1 * c2)} := by
    rw [pullback_pullbackIdeal_eq_spanIn_image L hc hz h₁ hz1 h₀ hd0]
    exact spanIn_image_eq_singleton_of_eq i hzy.1 (by rw [← L.idls.pull_at A.F.var h₀ hyl hy0]; exact eIa)
  have e2 : pullback B.space (pullbackIdeal i A.space (mulIdeal I2 J1)) z = spanIn z {i (b * a' * c2 * c1)} := by
    rw [pullback_pullbackIdeal_eq_spanIn_image L hc hz h₁ hz1 h₀ hd0]
    exact spanIn_image_eq_singleton_of_eq i hzy.1 (by rw [← L.idls.pull_at A.F.var h₀ hyl hy0]; exact eIb)
  refine ⟨i (a * b' * c1 * c2) * ∏ t, v t ^ ep t, i (b * a' * c2 * c1) * ∏ t, v t ^ em t,
    mul_mem_monomials (map_mem_monomials_of_isCube L hc hyl h₀ hy0 hz h₁ hz1 hzy hα) (prod_pow_vars_mem_monomials L Fm hc hz h₁ hz1 ep),
    mul_mem_monomials (map_mem_monomials_of_isCube L hc hyl h₀ hy0 hz h₁ hz1 hzy hβ) (prod_pow_vars_mem_monomials L Fm hc hz h₁ hz1 em), ?_, ?_⟩
  · rw [(pops _ _).2.1, addIdeal_apply_eq_spanIn_union (G := {i (a * b' * c1 * c2) * ∏ t, v t ^ ep t}) (H := {i (b * a' * c2 * c1) * ∏ t, v t ^ em t})]
    · rfl
    · rw [(pops _ _).1, mulIdeal_apply_eq_spanIn_mul e1 (pullback_principalIdeal h₁ hz1 _), Set.singleton_mul_singleton]
    · rw [(pops _ _).1, mulIdeal_apply_eq_spanIn_mul e2 (pullback_principalIdeal h₁ hz1 _), Set.singleton_mul_singleton]
  · have vt : ∀ t, v t ≠ 0 := fun t => (var_mem_monomials L Fm hc hz h₁ hz1 t).2.1
    have nz : ∀ x ∈ monomials A.boundaryIdeal y, i x ≠ 0 := fun x hx => by simpa using hx.2.1
    have na := nz a ha
    have nb := nz b hb
    have na' := nz a' ha'
    have nb' := nz b' hb'
    have nc1 := nz c1 mc1
    have nc2 := nz c2 mc2
    have nP : ∀ m : ι → ℤ, (∏ t, v t ^ m t) ≠ 0 := fun m =>
      Finset.prod_ne_zero_iff.2 (fun t _ => zpow_ne_zero _ (vt t))
    have nQ : ∀ m : ι → ℕ, (∏ t, v t ^ m t) ≠ 0 := fun m =>
      Finset.prod_ne_zero_iff.2 (fun t _ => pow_ne_zero _ (vt t))
    have hsw := prod_zpow_mul_prod_pow_toNat_comm vt n n'
    set F := i a / i b * ∏ t, v t ^ n t with hF
    set F' := i a' / i b' * ∏ t, v t ^ n' t with hF'
    set g := i (a * b' * c1 * c2) * ∏ t, v t ^ ep t with hg
    set h := i (b * a' * c2 * c1) * ∏ t, v t ^ em t with hh
    have key : F * h = F' * g := by
      have l1 : F * h = (i a * i a' * i c1 * i c2) * ((∏ t, v t ^ n t) * ∏ t, v t ^ em t) := by
        rw [hF, hh]; simp only [map_mul]; field_simp
      have l2 : F' * g = (i a * i a' * i c1 * i c2) * ((∏ t, v t ^ n' t) * ∏ t, v t ^ ep t) := by
        rw [hF', hg]; simp only [map_mul]; field_simp
      rw [l1, l2, hsw]
    have nF : F ≠ 0 := mul_ne_zero (div_ne_zero na nb) (nP n)
    have nF' : F' ≠ 0 := mul_ne_zero (div_ne_zero na' nb') (nP n')
    have ng : g ≠ 0 := mul_ne_zero (by
      simp only [map_mul]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero na nb') nc1) nc2) (nQ ep)
    have nh : h ≠ 0 := mul_ne_zero (by
      simp only [map_mul]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero nb na') nc2) nc1) (nQ em)
    refine ⟨fun r hr e => ?_, fun r hr e => ?_⟩
    · have : F' = r * F := by
        apply mul_right_cancel₀ ng
        rw [← key, e]; ring
      rw [this, mul_div_assoc, div_self nF, mul_one]; exact hr
    · have : F = r * F' := by
        apply mul_right_cancel₀ nh
        rw [key, e]; ring
      rw [this, mul_div_assoc, div_self nF', mul_one]; exact hr
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end StablePairPullback

section StableBlowupOrdersQuotients

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem exists_isStable_isPrincipalAt_orders_quotients (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hMonomialIsQuotientOfStable : BallFamilies.MonomialIsQuotientOfStable k) (hc : IsCube A B i v N)
    {s : IdealSheaf k A.K} (hs : A.IsStable s) {y : Subalgebra k A.K} (hy : y ∈ normalizedBlowup A.space s) (S : Finset B.K)
    (hS : ∀ f ∈ S, ∃ a ∈ monomials A.boundaryIdeal y, ∃ b ∈ monomials A.boundaryIdeal y, ∃ n : ι → ℤ, f = i a / i b * ∏ t, v t ^ n t)
    (Q : Finset (B.K × B.K)) (hQ : ∀ q ∈ Q, q.1 ∈ S ∧ q.2 ∈ S) :
    ∃ I, B.IsStable I ∧ ∀ z : Subalgebra k B.K, BirationalSubalgebras.IsLocalSubalgebra z → (∃ R ∈ B.space, Dominates z R) → Dominates z (y.map i) →
      (∃ T ⊆ monomials B.boundaryIdeal z, T.Finite ∧ T.Nonempty ∧ pullback B.space I z = spanIn z T) ∧
      (IsPrincipalAt (pullback B.space I) z → ∀ q ∈ Q, q.1 / q.2 ∈ z ∨ q.2 / q.1 ∈ z) := by
  classical
  revert hQ
  refine Finset.induction_on Q ?_ ?_
  · intro _
    refine ⟨B.oneIdeal, (C.see.st B).1, fun z hz ⟨R₁, h₁, hz1⟩ _ => ⟨⟨{1}, ?_, Set.finite_singleton _,
      Set.singleton_nonempty _, ?_⟩, fun _ q hq => by simp at hq⟩⟩
    · rw [Set.singleton_subset_iff]
      exact one_mem_monomials (boundaryIdeal_subset L hz h₁ hz1)
    · rw [L.idls.pull_at B.F.var h₁ hz hz1, spanIn_one]
      exact spanIn_coe_of_le hz1.1
  · intro q Q _ ih hQ
    obtain ⟨I, hI, hIz⟩ := ih (fun q' hq' => hQ q' (Finset.mem_insert_of_mem hq'))
    obtain ⟨h1, h2⟩ := hQ q (Finset.mem_insert_self q Q)
    obtain ⟨P, hP, hPz⟩ := exists_isStable_pullback_eq_spanIn_pair L Fm C hMonomialIsQuotientOfStable hc hs hy (hS _ h1) (hS _ h2)
    refine ⟨mulIdeal P I, ((C.see.st B).2.2 _ _ hP hI).1, fun z hz hzB hzy => ?_⟩
    obtain ⟨R₁, h₁, hz1⟩ := hzB
    obtain ⟨⟨T, hTm, hTf, hTn, eT⟩, hpr⟩ := hIz z hz ⟨R₁, h₁, hz1⟩ hzy
    obtain ⟨g, h, hg, hh, eP, hgh, hhg⟩ := hPz z hz ⟨R₁, h₁, hz1⟩ hzy
    have eM : pullback B.space (mulIdeal P I) z = spanIn z (({g, h} : Set B.K) * T) := by
      rw [(L.idls.pull_ops (I := P) (J := I) B.F.var hz ⟨R₁, h₁, hz1⟩).1, mulIdeal_apply_eq_spanIn_mul eP eT]
    have hF2 : (({g, h} : Set B.K) * T).Finite :=
      Set.Finite.mul ((Set.finite_singleton h).insert g) hTf
    have hN2 : (({g, h} : Set B.K) * T).Nonempty :=
      Set.Nonempty.mul (Set.insert_nonempty g {h}) hTn
    refine ⟨⟨({g, h} : Set B.K) * T, ?_, hF2, hN2, eM⟩, ?_⟩
    · rintro _ ⟨x, hx, t, ht, rfl⟩
      rcases hx with e | e
      · rw [e]
        exact mul_mem_monomials hg (hTm ht)
      · rw [Set.mem_singleton_iff.1 e]
        exact mul_mem_monomials hh (hTm ht)
    · rintro ⟨w, hw⟩
      rw [eM] at hw
      have hw' : span z ({g, h} : Set B.K) * span z T = span z {w} := by
        rw [span_mul_span]
        exact SetLike.coe_injective hw
      obtain ⟨t0, ht0⟩ := hTn
      have hw0 : w ≠ 0 := by
        rintro rfl
        have hmem : g * t0 ∈ span z ({g, h} : Set B.K) * span z T :=
          mul_mem_mul (subset_span (Set.mem_insert g _)) (subset_span ht0)
        rw [hw', Set.singleton_zero, span_zero, mem_bot] at hmem
        exact mul_ne_zero hg.2.1 (hTm ht0).2.1 hmem
      obtain ⟨a1, ha1, e1⟩ := L.base.princ_factor hz hw0 hw'
      obtain ⟨a2, -, e2⟩ := L.base.princ_factor hz hw0 (by rw [mul_comm]; exact hw')
      have prI' : IsPrincipalAt (pullback B.space I) z :=
        ⟨a2, by rw [eT]; exact congrArg (fun M : Submodule z B.K => (M : Set B.K)) e2⟩
      have hgh' : spanIn z ({g, h} : Set B.K) = spanIn z {a1} :=
        congrArg (fun M : Submodule z B.K => (M : Set B.K)) e1
      obtain ⟨t, ht, -, et⟩ := L.base.gen_of_princ hz ha1 hgh'
      intro q' hq'
      rcases Finset.mem_insert.1 hq' with e | hq'
      · subst e
        rcases ht with e | e
        · have hmem : h ∈ spanIn z {t} := by
            rw [← et]
            exact mem_spanIn_of_mem (Set.mem_insert_of_mem _ rfl)
          rw [e] at hmem
          obtain ⟨r, hr, e'⟩ := mem_spanIn_singleton_iff.1 hmem
          exact Or.inr (hgh r hr e')
        · have hmem : g ∈ spanIn z {t} := by
            rw [← et]
            exact mem_spanIn_of_mem (Set.mem_insert _ _)
          rw [Set.mem_singleton_iff.1 e] at hmem
          obtain ⟨r, hr, e'⟩ := mem_spanIn_singleton_iff.1 hmem
          exact Or.inl (hhg r hr e')
      · exact hpr prI' q' hq'
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end StableBlowupOrdersQuotients

section UnitBall

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K) (h : w.R = ⊤)
include h

theorem mem_support (x : K) : x ∈ w.R := by rw [h]; exact Algebra.mem_top

theorem toFun_zero : w.v 0 = 0 := (w.supp 0 (mem_support w h 0)).2 (fun hu => hu.2.1 rfl)

theorem toFun_mul (x y : K) : w.v (x * y) = w.v x * w.v y := w.mul x (mem_support w h x) y (mem_support w h y)

theorem toFun_add_le_max (x y : K) : w.v (x + y) ≤ max (w.v x) (w.v y) := w.add x (mem_support w h x) y (mem_support w h y)

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h1 : w.v (-1) * w.v (-1) = 1 := by rw [← toFun_mul w h, neg_one_mul, neg_neg, w.one]
  have h2 := w.nonneg (-1)
  nlinarith

theorem toFun_neg (x : K) : w.v (-x) = w.v x := by
  rw [neg_eq_neg_one_mul, toFun_mul w h, toFun_neg_one w h, one_mul]

theorem toFun_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ j ∈ s, w.v (f j) ≤ M) :
    w.v (∑ j ∈ s, f j) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero w h, hM]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (toFun_add_le_max w h _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

noncomputable def monoidWithZeroHom : K →*₀ ℝ where
  toFun := w.v
  map_zero' := toFun_zero w h
  map_one' := w.one
  map_mul' := toFun_mul w h

theorem monoidWithZeroHom_apply (x : K) : monoidWithZeroHom w h x = w.v x := rfl

def unitBall : Subalgebra k K where
  carrier := {x | w.v x ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [toFun_mul w h]; exact mul_le_one₀ ha (w.nonneg b) hb
  add_mem' := fun ha hb => (toFun_add_le_max w h _ _).trans (max_le ha hb)
  algebraMap_mem' := fun c => w.triv c

theorem mem_unitBall_iff {x : K} : x ∈ unitBall w h ↔ w.v x ≤ 1 := Iff.rfl

theorem toFun_le_one_of_isIntegral {A : Subalgebra k K} (hA : ∀ a ∈ A, w.v a ≤ 1) {x : K} (hx : IsIntegral A x) :
    w.v x ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨p, hpm, hp⟩ := hx
  set n := p.natDegree
  have hn : 0 < n := by
    by_contra h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpm (by omega)
    rw [this, Polynomial.eval₂_one] at hp
    exact one_ne_zero hp
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hpm.coeff_natDegree, map_one, one_mul] at hp
  have e : x ^ n = -∑ j ∈ Finset.range n, (algebraMap A K) (p.coeff j) * x ^ j := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hp
  have hx1 : 0 ≤ w.v x := w.nonneg x
  have hb : w.v (∑ j ∈ Finset.range n, (algebraMap A K) (p.coeff j) * x ^ j) ≤ w.v x ^ (n - 1) := by
    apply toFun_sum_le w h _ _ (pow_nonneg hx1 _)
    intro j hj
    rw [Finset.mem_range] at hj
    rw [toFun_mul w h, ← monoidWithZeroHom_apply w h (x ^ j), map_pow, monoidWithZeroHom_apply]
    have hc : w.v ((algebraMap A K) (p.coeff j)) ≤ 1 := hA _ (p.coeff j).2
    have hp' : w.v x ^ j ≤ w.v x ^ (n - 1) := pow_le_pow_right₀ hlt.le (by omega)
    calc w.v ((algebraMap A K) (p.coeff j)) * w.v x ^ j ≤ 1 * w.v x ^ (n - 1) :=
          mul_le_mul hc hp' (pow_nonneg hx1 _) zero_le_one
      _ = _ := one_mul _
  rw [← toFun_neg w h, ← e, ← monoidWithZeroHom_apply w h (x ^ n), map_pow, monoidWithZeroHom_apply] at hb
  have : w.v x ^ n = w.v x * w.v x ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this] at hb
  have hpos : 0 < w.v x ^ (n - 1) := pow_pos (by linarith) _
  nlinarith
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

end UnitBall
