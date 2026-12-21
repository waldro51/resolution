module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition

@[expose] public section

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
