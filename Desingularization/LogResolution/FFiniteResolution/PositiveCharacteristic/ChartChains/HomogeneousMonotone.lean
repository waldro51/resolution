module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions

@[expose] public section

section ValuationSubalgebraComap

section SpanProducts

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra k K} (h₁ : Dominates a b) (h₂ : Dominates b c) : Dominates a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem spanIn_subset_spanIn_of_le {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) (S : Set K) :
    spanIn R₁ S ⊆ spanIn R₂ S := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := by simp [Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem span_spanIn_eq_span_of_le {R O : Subalgebra k K} (h : R ≤ O) (X : Set K) :
    Submodule.span O (spanIn R X) = Submodule.span O X := by
  refine le_antisymm ?_ (Submodule.span_mono ?_)
  · rw [Submodule.span_le]; exact spanIn_subset_spanIn_of_le h X
  · intro x hx; exact (Submodule.subset_span hx : x ∈ Submodule.span R X)

theorem span_products_eq_span_mul_span (O : Subalgebra k K) (X Y : Set K) :
    Submodule.span O {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b} = Submodule.span O X * Submodule.span O Y := by
  rw [Submodule.span_mul_span]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem mem_spanIn_singleton {R : Subalgebra k K} {f g : K} : f ∈ spanIn R {g} ↔ ∃ a ∈ R, f = a * g := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, by simp [Subalgebra.smul_def]⟩

theorem mulIdeal_principalIdeal (a b : K) : mulIdeal (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.principalIdeal (k := k) a) (Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.principalIdeal b) = Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.principalIdeal (a * b) := by
  funext R
  simp only [mulIdeal, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.principalIdeal]
  apply le_antisymm
  · show spanIn R _ ⊆ spanIn R _
    simp only [spanIn]
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine (Submodule.span_le.2 ?_) hx
    rintro f ⟨a', ha', b', hb', rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 ha'
    obtain ⟨s, hs, rfl⟩ := mem_spanIn_singleton.1 hb'
    have : r * a * (s * b) = (r * s) * (a * b) := by ring
    rw [SetLike.mem_coe, this]
    exact (mem_spanIn_singleton (R := R)).2 ⟨r * s, R.mul_mem hr hs, rfl⟩
  · show spanIn R _ ⊆ spanIn R _
    simp only [spanIn]
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine (Submodule.span_le.2 ?_) hx
    rintro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact Submodule.subset_span ⟨a, Submodule.subset_span rfl, b, Submodule.subset_span rfl, rfl⟩

theorem principalIdeal_one : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.principalIdeal (k := k) (1 : K) = fun R : Subalgebra k K => (R : Set K) := by
  funext R
  ext x
  simp only [Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.principalIdeal]
  rw [mem_spanIn_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro hx; exact ⟨x, hx, by ring⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages

end SpanProducts

section ValuationSubalgebraComap

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_span_image_of_mem_span_comap (h : K →ₐ[k] K') (O : Subalgebra k K') {X : Set K} {x : K}
    (hx : x ∈ Submodule.span (O.comap h) X) : h x ∈ Submodule.span O (h '' X) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    have e : h (r • x) = (⟨h (r : K), r.2⟩ : O) • h x := by simp [Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem span_image_spanIn_of_le_comap (h : K →ₐ[k] K') (O : Subalgebra k K') {R : Subalgebra k K} (hR : R ≤ O.comap h) (X : Set K) :
    Submodule.span O (h '' spanIn R X) = Submodule.span O (h '' X) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (Submodule.subset_span)))
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_span_image_of_mem_span_comap h O (spanIn_subset_spanIn_of_le hR X hx)

theorem image_products_eq_products_image (h : K →ₐ[k] K') (X Y : Set K) :
    h '' {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b} = {f | ∃ a ∈ h '' X, ∃ b ∈ h '' Y, f = a * b} := by
  ext f
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨h a, ⟨a, ha, rfl⟩, h b, ⟨b, hb, rfl⟩, map_mul h a b⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul h a b⟩

theorem isValuationSubalgebra_comap (h : K →ₐ[k] K') {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) : IsValuationSubalgebra (O.comap h) := by
  intro x
  rcases hO (h x) with hx | hx
  · exact Or.inl hx
  · right; show h x⁻¹ ∈ O; rw [map_inv₀]; exact hx

theorem map_mem_nonUnitsIn_map (h : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (hx : x ∈ nonUnitsIn R) : h x ∈ nonUnitsIn (R.map h) := by
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro ⟨_, hne, ⟨r, hr, he⟩⟩
  apply hx.2
  have hx0 : x ≠ 0 := by rintro rfl; exact hne (map_zero h)
  refine ⟨hx.1, hx0, ?_⟩
  have : x⁻¹ = r := by
    apply h.toRingHom.injective
    show h x⁻¹ = h r
    rw [map_inv₀]; exact he.symm
  rw [this]; exact hr

theorem dominates_comap_of_dominates_map (h : K →ₐ[k] K') {O : Subalgebra k K'} {R : Subalgebra k K} (hd : Dominates O (R.map h)) :
    Dominates (O.comap h) R := by
  refine ⟨fun r hr => hd.1 ⟨r, hr, rfl⟩, fun x hx => ⟨hd.1 ⟨x, hx.1, rfl⟩, ?_⟩⟩
  rintro ⟨_, hx0, hinv⟩
  apply (hd.2 (map_mem_nonUnitsIn_map h hx)).2
  refine ⟨hd.1 ⟨x, hx.1, rfl⟩, fun h0 => hx0 (by simpa using h0), ?_⟩
  have : h x⁻¹ ∈ O := hinv
  rwa [map_inv₀] at this

theorem comap_comap {K'' : Type u} [Field K''] [Algebra k K''] (i : K →ₐ[k] K') (j : K' →ₐ[k] K'')
    (O : Subalgebra k K'') : (O.comap j).comap i = O.comap (j.comp i) := Subalgebra.ext fun _ => Iff.rfl

theorem setOf_dominated_map_eq_image {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (h : K →ₐ[k] K') {O Q : Subalgebra k K'} {R₁ : Subalgebra k K}
    (J : IdealSheaf k K) (hR₁ : R₁ ∈ W) (hO : IsValuationSubalgebra O) (hOQ : Dominates O Q) (hQ : Dominates Q (R₁.map h)) :
    {g | ∃ R ∈ W, Dominates Q (R.map h) ∧ ∃ f ∈ J R, g = h f} = h '' J R₁ := by
  ext g
  constructor
  · rintro ⟨R, hR, hd, f, hf, rfl⟩
    have e : R = R₁ := hW.2 R hR R₁ hR₁ (O.comap h) (isValuationSubalgebra_comap h hO)
      (dominates_comap_of_dominates_map h (dominates_trans hOQ hd)) (dominates_comap_of_dominates_map h (dominates_trans hOQ hQ))
    subst e
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₁, hR₁, hQ, f, hf, rfl⟩

theorem setOf_dominated_eq {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {O Q R₁ : Subalgebra k K} (J : IdealSheaf k K) (hR₁ : R₁ ∈ W)
    (hO : IsValuationSubalgebra O) (hOQ : Dominates O Q) (hQ : Dominates Q R₁) :
    {f | ∃ R ∈ W, Dominates Q R ∧ f ∈ J R} = J R₁ := by
  ext g
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    have e : R = R₁ := hW.2 R hR R₁ hR₁ O hO (dominates_trans hOQ hd) (dominates_trans hOQ hQ)
    subst e; exact hf
  · intro hg; exact ⟨R₁, hR₁, hQ, hg⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radicalIn_mono {R S : Subalgebra k K} (h : R ≤ S) {T : Set K} : radicalIn R T ⊆ radicalIn S T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_spanIn_of_le h T hn⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {m f : K} (hm : m ∈ R) :
    f ∈ radicalIn R {m} ↔ ∃ hf : f ∈ R, (⟨f, hf⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, n, ?_⟩
    obtain ⟨a, ha, he⟩ := mem_spanIn_singleton.1 hn
    rw [Ideal.mem_span_singleton']
    exact ⟨⟨a, ha⟩, Subtype.ext (by simp [he])⟩
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, n, ?_⟩
    rw [Ideal.mem_span_singleton'] at hn
    obtain ⟨a, ha⟩ := hn
    refine mem_spanIn_singleton.2 ⟨a, a.2, ?_⟩
    have := congrArg Subtype.val ha
    simp at this
    rw [← this]

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k K} {m : K} (hm : m ∈ R) {X : Set K} (hX : X ⊆ radicalIn R {m}) :
    spanIn R X ⊆ radicalIn R {m} := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact ⟨R.zero_mem, 1, mem_spanIn_singleton.2 ⟨0, R.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx', hx''⟩ := (mem_radicalIn_singleton_iff hm).1 hx
    obtain ⟨hy', hy''⟩ := (mem_radicalIn_singleton_iff hm).1 hy
    exact (mem_radicalIn_singleton_iff hm).2 ⟨R.add_mem hx' hy', by simpa using (Ideal.radical _).add_mem hx'' hy''⟩
  | smul r x _ hx =>
    obtain ⟨hx', hx''⟩ := (mem_radicalIn_singleton_iff hm).1 hx
    refine (mem_radicalIn_singleton_iff hm).2 ⟨by rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx', ?_⟩
    have := (Ideal.radical _).mul_mem_left r hx''
    convert this using 1
    exact Subtype.ext (by simp [Subalgebra.smul_def])

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨_, b, hb⟩ := hm'.2.2 hf
  refine ⟨hfR, a + b, ?_⟩
  obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton.1 ha
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton.1 hb
  refine mem_spanIn_singleton.2 ⟨r * s, R.mul_mem hr hs, ?_⟩
  rw [pow_add, hr', hs']; ring

theorem mul_prod_pow_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {ι : Type} (x : ι → K) (d : ι → ℕ)
    (hx : ∀ b, x b ∈ monomials π R) (s : Finset ι) : ∀ m ∈ monomials π R, m * ∏ b ∈ s, x b ^ d b ∈ monomials π R := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simpa using hm
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, ← mul_assoc]
    refine ih _ ?_
    clear ih
    induction d a with
    | zero => simpa using hm
    | succ e ihe => rw [pow_succ, ← mul_assoc]; exact mul_mem_monomials ihe (hx a)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages

end ValuationSubalgebraComap

end ValuationSubalgebraComap

section MonomialGenerator

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_principalIdeal_prod (hSee : SeeingProperties k) (B : LocalizedFrame k) {ι : Type} (x : ι → B.K) (hx : ∀ a, B.IsStable (principalIdeal (x a)))
    (s : Finset ι) : B.IsStable (principalIdeal (∏ b ∈ s, x b)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, principalIdeal_one]
    exact (hSee.st B).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mulIdeal_principalIdeal]
    exact ((hSee.st B).2.2 _ _ (hx a) ih).1

theorem isStable_principalIdeal_pow (hSee : SeeingProperties k) (B : LocalizedFrame k) (x : B.K) (hx : B.IsStable (principalIdeal x)) (n : ℕ) : B.IsStable (principalIdeal (x ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, principalIdeal_one]
    exact (hSee.st B).1
  | succ n ih =>
    rw [pow_succ, ← mulIdeal_principalIdeal]
    exact ((hSee.st B).2.2 _ _ ih hx).1

theorem pullback_principalIdeal (hL : CommutativeAlgebraHypotheses k) (B : LocalizedFrame k) (c : B.K) {y' R' : Subalgebra k B.K} (hy : BirationalSubalgebras.IsLocalSubalgebra y') (hR' : R' ∈ B.space)
    (hd : Dominates y' R') : pullback B.space (principalIdeal c) y' = spanIn y' {c} := by
  rw [hL.idls.pull_at B.F.var hR' hy hd]
  show ((Submodule.span y' (spanIn R' {c}) : Submodule y' B.K) : Set B.K) = _
  rw [span_spanIn_eq_span_of_le hd.1]
  rfl

theorem exists_monomial_generator_of_isPrincipalAt (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) (B : LocalizedFrame k) (a : IdealSheaf k B.K) (ha : B.IsStable a) {y' R' : Subalgebra k B.K}
    (hy : IsPoint y') (hR' : R' ∈ B.space) (hd : Dominates y' R') (hP : IsPrincipalAt (pullback B.space a) y') :
    ∃ m ∈ monomials B.boundaryIdeal y', ∀ O : Subalgebra k B.K, y' ≤ O →
      Submodule.span O (a R') = Submodule.span O {m} := by
  obtain ⟨hyL, hyN, -⟩ := hL.base.pt hy
  have hQ : B.F.IsAdmissibleIdeal B.space a := ha.1
  obtain ⟨g, hg⟩ := hP
  rw [hL.idls.pull_at B.F.var hR' hyL hd] at hg
  obtain ⟨R'', hR'', hdR''⟩ := hL.normalizedBlowup.up B.F.var hQ.1 hR' hyL hyN hd ⟨g, hg⟩
  have hPr'' : IsPrincipalAt (pullback B.space a) R'' := (hL.normalizedBlowup.var B.F.var hQ.1).2.2.1 R'' hR''
  obtain ⟨m, hm, hma, -⟩ := hC.cn.pr_mono (F := B.F) hQ hQ hR'' hPr''
  obtain ⟨R₂, hR₂, j₀, hj₀, hj₀0, A₂, hA₂, hsp, hd₂⟩ := hR''
  have hR''L : BirationalSubalgebras.IsLocalSubalgebra R'' := (hL.base.spec_iff.1 hsp).1
  have e : R₂ = R' := hL.var.dom_eq B.F.var hR₂ hR' hyL (dominates_trans hdR'' hd₂) hd
  subst e
  rw [hL.idls.pull_at B.F.var hR₂ hR''L hd₂] at hma
  have hmy : m ∈ monomials B.boundaryIdeal y' := by
    refine ⟨hdR''.1 hm.1, hm.2.1, ?_⟩
    show pullback B.space B.F.π y' ⊆ _
    rw [hL.idls.pull_at B.F.var hR₂ hyL hd]
    refine spanIn_subset_radicalIn_singleton (hdR''.1 hm.1) (fun f hf => radicalIn_mono hdR''.1 (hm.2.2 ?_))
    show f ∈ pullback B.space B.F.π R''
    rw [hL.idls.pull_at B.F.var hR₂ hR''L hd₂]
    exact Submodule.subset_span hf
  refine ⟨m, hmy, fun O hO => ?_⟩
  rw [← span_spanIn_eq_span_of_le (hdR''.1.trans hO) (a R₂), hma, span_spanIn_eq_span_of_le (hdR''.1.trans hO)]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages

end MonomialGenerator

section SpanImageComap

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_image_mul_right (O : Subalgebra k K) (X : Set K) (q : K) :
    Submodule.span O ((fun g => g * q) '' X) = Submodule.span O X * Submodule.span O {q} := by
  rw [← span_products_eq_span_mul_span]
  congr 1
  ext f
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, q, rfl, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨a, ha, rfl⟩

theorem span_image_span_comap (h : K →ₐ[k] K') (O : Subalgebra k K') (X : Set K) :
    Submodule.span O (h '' (Submodule.span (O.comap h) X : Set K)) = Submodule.span O (h '' X) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (Submodule.subset_span)))
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_span_image_of_mem_span_comap h O hx

theorem span_image_eq_of_span_comap_eq (h : K →ₐ[k] K') (O : Subalgebra k K') {X Y : Set K}
    (e : Submodule.span (O.comap h) X = Submodule.span (O.comap h) Y) :
    Submodule.span O (h '' X) = Submodule.span O (h '' Y) := by
  rw [← span_image_span_comap h O X, e, span_image_span_comap]
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem span_eq_of_integralClosureIdeal_eq (hL : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {R O : Subalgebra k K}
    {I I' : Set K} (hR : spanIn R I = I) (hR' : spanIn R I' = I') (e : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I') (hO : IsValuationSubalgebra O)
    (hRO : R ≤ O) : Submodule.span O I = Submodule.span O I' := by
  have key : ∀ {X Y : Set K}, spanIn R X = X → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R X = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R Y →
      Submodule.span O X ≤ Submodule.span O Y := by
    intro X Y hX eXY
    rw [Submodule.span_le]
    intro x hx
    have h1 : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R X := (hL.icl.span (R := R) (I := X)).2.2.1 (by rw [hX]; exact hx)
    rw [eXY] at h1
    exact (hL.icl.val.1 h1) O hO hRO
  exact le_antisymm (key hR e) (key hR' e.symm)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages

end SpanImageComap

section HomogeneousMonotone

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem spanIn_idem {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (X : Set K) :
    spanIn R (spanIn R X) = spanIn R X := by
  show ((Submodule.span R (spanIn R X) : Submodule R K) : Set K) = _
  rw [span_spanIn_eq_span_of_le le_rfl]; rfl

theorem span_spanIn_of_le {K : Type u} [Field K] [Algebra k K] {O y : Subalgebra k K} (h : y ≤ O) (X : Set K) :
    Submodule.span O (spanIn y X) = Submodule.span O X := span_spanIn_eq_span_of_le h X
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem homogeneousMonotone_of_orderCalculus (hL : CommutativeAlgebraHypotheses k) (hFL : FamilyProperties k) (hC : OrderCalculus k) (hMC : MonomialsMapToCube k) (hPC : PrincipalPullbackToCube k) :
    IntegralClosureMonomialOnSquare k := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU Ξ₁ S J n z hcube hsq hΞ hJ hhom hz hzR hprin
  have hx : ∀ a, B.IsStable (principalIdeal (jc (μ a))) := fun a => ((hFL.cubeProperties _ _ _ _ _ _ hsq.BU).2.2.2.2.2.1 a).1
  have hPst : B.IsStable (principalIdeal (jc ((∏ b, μ b) ^ n))) := by
    have := isStable_principalIdeal_pow hC.see B _ (isStable_principalIdeal_prod hC.see B _ hx Finset.univ) n
    simpa [map_pow, map_prod] using this
  refine ⟨principalIdeal (jc ((∏ b, μ b) ^ n)), hPst, fun y' hy' ⟨R', hR', hd⟩ => pullback_principalIdeal hL B _ hy' hR' hd, ?_⟩
  rintro y' hy' ⟨R'₀, hR'₀, hd₀⟩ hdz
  have hyL : BirationalSubalgebras.IsLocalSubalgebra y' := (hL.base.pt hy').1
  have hmono : ∀ d ∈ S, ∃ m ∈ monomials B.boundaryIdeal y', ∀ O : Subalgebra k B.K, y' ≤ O →
      Submodule.span O (pullbackIdeal (jc.comp ic) A₀.space (J d) R'₀) = Submodule.span O {m} := fun d hd =>
    exists_monomial_generator_of_isPrincipalAt hL hC B _ ((hFL.cubeProperties _ _ _ _ _ _ hsq.B0).2.2.2.1 _ (hJ d)) hy' hR'₀ hd₀
      (hPC A₀ Ac AU B ι υ ic μ iU u N jc jU hsq (J d) (hJ d) z y' hz hzR hy' ⟨R'₀, hR'₀, hd₀⟩ hdz (hprin d hd))
  choose! m hm hmO using hmono
  have hmu : ∀ b, jc (μ b) ∈ monomials B.boundaryIdeal y' :=
    (hMC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU y' hyL ⟨R'₀, hR'₀, hd₀⟩).1
  refine ⟨⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}, ?_, ?_⟩
  · intro x hx'
    simp only [Set.mem_iUnion, Set.image_singleton, Set.mem_singleton_iff] at hx'
    obtain ⟨d, hd, rfl⟩ := hx'
    exact mul_prod_pow_mem_monomials _ d hmu Finset.univ _ (hm d hd)
  ext f
  rw [hL.icl.val_dom hyL, hL.icl.val_dom hyL]
  refine forall_congr' fun O => imp_congr_right fun hO => imp_congr_right fun hOy => ?_
  suffices key : Submodule.span O (pullback B.space (mulIdeal (pullbackIdeal jc Ac.space Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) by
    simp only [spanIn]; rw [key]
  have hR'X : R'₀ ∈ monomialCube jc Ac.F.X Ac.F.π (fun a => jU (u a)) N := hsq.Bc.X_eq ▸ hR'₀
  obtain ⟨R₀, hR₀, hdR₀, -⟩ := hR'X
  have hR₀X : R₀ ∈ monomialCube ic A₀.F.X A₀.F.π μ (fun _ => 1) := hcube.X_eq ▸ hR₀
  obtain ⟨R₀s, hR₀s, hdR₀s, -⟩ := hR₀X
  have hR'X0 : R'₀ ∈ monomialCube (jc.comp ic) A₀.F.X A₀.F.π (Sum.elim (fun b => jc (μ b)) fun a => jU (u a))
      (Sum.elim (fun _ => 1) N) := hsq.B0.X_eq ▸ hR'₀
  obtain ⟨R₁, hR₁, hdR₁, -⟩ := hR'X0
  have hOR' : Dominates O R'₀ := dominates_trans hOy hd₀
  have hOc : Dominates (O.comap jc) R₀ := dominates_comap_of_dominates_map jc (dominates_trans hOR' hdR₀)
  have hOcc : Dominates ((O.comap jc).comap ic) R₀s := dominates_comap_of_dominates_map ic (dominates_trans hOc hdR₀s)
  have hOval : IsValuationSubalgebra (O.comap jc) := isValuationSubalgebra_comap jc hO
  have e₁ : R₁ = R₀s := A₀.F.var.2 R₁ hR₁ R₀s hR₀s (O.comap (jc.comp ic)) (isValuationSubalgebra_comap _ hO)
    (dominates_comap_of_dominates_map _ (dominates_trans hOR' hdR₁)) (by rw [← comap_comap]; exact hOcc)
  have hL1 : Submodule.span O (pullback B.space (mulIdeal (pullbackIdeal jc Ac.space Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (spanIn y' _) = _
    rw [span_spanIn_of_le hOy.1, setOf_dominated_eq B.F.var _ hR'₀ hO hOy hd₀]
    show Submodule.span O (spanIn R'₀ _) = _
    rw [span_spanIn_eq_span_of_le hOR'.1, span_products_eq_span_mul_span]
    congr 1
    · show Submodule.span O (spanIn R'₀ _) = _
      rw [span_spanIn_eq_span_of_le hOR'.1, setOf_dominated_map_eq_image Ac.F.var jc Ξ₁ hR₀ hO hOR' hdR₀]
    · show Submodule.span O (spanIn R'₀ _) = _
      rw [span_spanIn_eq_span_of_le hOR'.1]
  have hH : Submodule.span O (jc '' monomialIdealSum A₀ Ac ic μ S J R₀) =
      Submodule.span O (jc '' mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) :=
    span_image_eq_of_span_comap_eq jc O (span_eq_of_integralClosureIdeal_eq hL (spanIn_idem _ _) (spanIn_idem _ _) (hhom R₀ hR₀) hOval hOc.1)
  have hM : Submodule.span O (jc '' mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (jc '' spanIn R₀ _) = _
    rw [span_image_spanIn_of_le_comap jc O hOc.1, image_products_eq_products_image, span_products_eq_span_mul_span]
    congr 1
    show Submodule.span O (jc '' spanIn R₀ _) = _
    rw [span_image_spanIn_of_le_comap jc O hOc.1, Set.image_singleton]
  have hHom : Submodule.span O (jc '' monomialIdealSum A₀ Ac ic μ S J R₀) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    show Submodule.span O (jc '' spanIn R₀ _) = _
    rw [span_image_spanIn_of_le_comap jc O hOc.1, Set.image_iUnion₂, Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [Set.image_image]
    have e2 : (fun g => jc (g * ∏ b, μ b ^ d b)) = (fun g => g * ∏ b, jc (μ b) ^ d b) ∘ jc := by
      funext g; simp [map_prod, map_pow]
    rw [e2, Set.image_comp, span_image_mul_right, ← hmO d hd O hOy.1]
    congr 1
    show Submodule.span O (jc '' spanIn R₀ _) = Submodule.span O (spanIn R'₀ _)
    rw [span_image_spanIn_of_le_comap jc O hOc.1, setOf_dominated_map_eq_image A₀.F.var ic (J d) hR₀s hOval hOc hdR₀s, Set.image_image,
      span_spanIn_eq_span_of_le hOR'.1, setOf_dominated_map_eq_image A₀.F.var (jc.comp ic) (J d) hR₁ hO hOR' hdR₁, e₁]
    rfl
  have hT : Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    rw [Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [span_image_mul_right]
  rw [hL1, ← hM, ← hH, hHom, hT]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end HomogeneousMonotone
