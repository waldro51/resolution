import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily

section NormalSubalgebraSpan

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeBlowupLiesOver
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalization_le_of_isValuationSubalgebra (hB : SubalgebraSpecProperties k) {A O : Subalgebra k K} (hO : IsValuationSubalgebra O) (h : A ≤ O) :
    GlobalPresentations.normalization A ≤ O := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact hB.normal_val.1 hx O hO h

theorem isNormal_normalization (hB : SubalgebraSpecProperties k) (A : Subalgebra k K) : BirationalSubalgebras.IsNormal (GlobalPresentations.normalization A) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  rw [hB.normal_val]
  intro O hO hAO
  exact hB.normal_val.1 hx O hO (normalization_le_of_isValuationSubalgebra hB hO hAO)

theorem normalization_le_of_isNormal (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : A ≤ R) (hR : BirationalSubalgebras.IsNormal R) :
    GlobalPresentations.normalization A ≤ R := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem normalization_mono (hB : SubalgebraSpecProperties k) {A A' : Subalgebra k K} (h : A ≤ A') :
    GlobalPresentations.normalization A ≤ GlobalPresentations.normalization A' :=
  normalization_le_of_isNormal hB (h.trans (le_normalization A')) (isNormal_normalization hB A')

theorem subset_spanIn (R : Subalgebra k K) (T : Set K) : T ⊆ spanIn R T :=
  Submodule.subset_span

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {T U : Set K} (h : T ⊆ spanIn R U) : spanIn R T ⊆ spanIn R U := by
  unfold spanIn at h ⊢
  exact Submodule.span_le.mpr h

theorem spanIn_mono_subalgebra {R R₂ : Subalgebra k K} (h : R ≤ R₂) (T : Set K) : spanIn R T ⊆ spanIn R₂ T := by
  intro x hx
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have e : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ a

theorem spanIn_spanIn_of_le {R R₂ : Subalgebra k K} (h : R ≤ R₂) (T : Set K) :
    spanIn R₂ (spanIn R T) = spanIn R₂ T := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (spanIn_mono_subalgebra h T)
  · exact spanIn_subset_of_subset_spanIn (fun x hx => subset_spanIn R₂ _ (subset_spanIn R T hx))

theorem mem_spanIn_singleton {R : Subalgebra k K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem image_spanIn_subset (i : K →ₐ[k] K') {R : Subalgebra k K} {R₂ : Subalgebra k K'} (h : R.map i ≤ R₂)
    (T : Set K) : i '' spanIn R T ⊆ spanIn R₂ (i '' T) := by
  rintro _ ⟨x, hx, rfl⟩
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have e : i (r • x) = (⟨i r, h ⟨r, r.2, rfl⟩⟩ : R₂) • i x := by
      show i ((r : K) * x) = i r * i x
      rw [map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ a

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R₂ : Subalgebra k K'} (h : R.map i ≤ R₂)
    (T : Set K) : spanIn R₂ (i '' spanIn R T) = spanIn R₂ (i '' T) := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (image_spanIn_subset i h T)
  · exact spanIn_subset_of_subset_spanIn (fun x hx => subset_spanIn R₂ _ (Set.image_mono (subset_spanIn R T) hx))

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h1 : Dominates R₁ R₂) (h2 : Dominates R₂ R₃) :
    Dominates R₁ R₃ :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map i) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0
  exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem isUnitIn_of_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (hx : x ∈ R) (h : IsUnitIn (R.map i) (i x)) :
    IsUnitIn R x := by
  obtain ⟨-, h0, b, hb, hbe⟩ := h
  refine ⟨hx, ?_, ?_⟩
  · intro hx0
    apply h0
    rw [hx0, map_zero]
  · have e : x⁻¹ = b := by
      apply i.toRingHom.injective
      show i x⁻¹ = i b
      rw [map_inv₀]
      exact hbe.symm
    rw [e]
    exact hb

theorem isUnitIn_comap_of_apply (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} (h : IsUnitIn R' (i x)) :
    IsUnitIn (R'.comap i) x := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0
    apply h.2.1
    simp [h0]
  · show i x⁻¹ ∈ R'
    rw [map_inv₀]
    exact h.2.2

theorem isUnitIn_apply_of_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} (h : IsUnitIn (R'.comap i) x) :
    IsUnitIn R' (i x) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0
    exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
  · rw [← map_inv₀]
    exact h.2.2

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left
    exact isUnitIn_comap_of_apply i h1
  · right
    have e : i (1 - x) = 1 - i x := by rw [map_sub, map_one]
    rw [← e] at h1
    exact isUnitIn_comap_of_apply i h1

theorem dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates R' (R.map i)) :
    Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  have hm : i x ∈ nonUnitsIn (R.map i) := ⟨⟨x, hx, rfl⟩, fun hu => hnu (isUnitIn_of_map i hx hu)⟩
  obtain ⟨hx', hnu'⟩ := h.2 hm
  exact ⟨hx', fun hu => hnu' (isUnitIn_apply_of_comap i hu)⟩

theorem dominates_map_of_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates (R'.comap i) R) : Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h.1 hx
  · rintro _ ⟨⟨x, hx, rfl⟩, hnu⟩
    have hm : x ∈ nonUnitsIn R := ⟨hx, fun hu => hnu (isUnitIn_map i hu)⟩
    obtain ⟨hx', hnu'⟩ := h.2 hm
    exact ⟨hx', fun hu => hnu' (isUnitIn_comap_of_apply i hu)⟩

theorem isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalSubalgebras.IsNormal R') : BirationalSubalgebras.IsNormal (R'.comap i) := by
  intro x hx
  let φ : (R'.comap i) →ₐ[k] R' := (i.comp (R'.comap i).val).codRestrict R' (fun z => z.2)
  have hc : (algebraMap R' K').comp φ.toRingHom = i.toRingHom.comp (algebraMap (R'.comap i) K) := by
    ext z
    rfl
  exact h (i x) (hx.map_of_comp_eq φ.toRingHom i.toRingHom hc)

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isLocalSubalgebra_and_isNormal_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W)
    (hR : R ∈ W) : IsLocalSubalgebra R ∧ BirationalSubalgebras.IsNormal R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  have hp := hB.pt ⟨A, hA, hRA⟩
  exact ⟨hp.1, hp.2.1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeBlowupLiesOver

end NormalSubalgebraSpan

section MonomialCubePullback

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeBlowupLiesOver
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pullback_monomialCube_pullbackIdeal (hExistsUniqueCenterMonomialCube : ExistsUniqueCenterOfMemMonomialCube k) (hV : VarietyProperties k) (i : K →ₐ[k] K') {ι : Type} [Fintype ι] {v : ι → K'}
    {N : ι → ℕ} {X : BirationalSpace k K} {π : IdealSheaf k K} (hQV : IsCubeVariables i v N) (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π)
    (hP : ∀ R ∈ X, IsPrincipalAt π R) {y' : Subalgebra k K'} (hloc : IsLocalSubalgebra (y'.comap i))
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) {R' : Subalgebra k K'} (hR' : R' ∈ monomialCube i X π v N)
    (hd : Dominates y' R') (hd0 : Dominates R' (R₀.map i)) (J : IdealSheaf k K) :
    pullback (monomialCube i X π v N) (pullbackIdeal i X J) y' = spanIn y' (i '' J R₀) := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro f ⟨R'', hR'', hd'', hf⟩
    obtain ⟨R₁, hR₁, hd1, -, -, -, -, hpull, -, -⟩ := hExistsUniqueCenterMonomialCube i ι v N X π hQV hX hπ hP R'' hR''
    have he : R₁ = R₀ := hV.dom_eq hX hR₁ hR₀ hloc (dominates_comap i (dominates_trans hd'' hd1))
      (dominates_comap i (dominates_trans hd hd0))
    rw [hpull J, he] at hf
    exact spanIn_mono_subalgebra hd''.1 _ hf
  · apply spanIn_subset_of_subset_spanIn
    rintro _ ⟨f, hf, rfl⟩
    exact subset_spanIn y' _ ⟨R', hR', hd, subset_spanIn R' _ ⟨R₀, hR₀, hd0, f, hf, rfl⟩⟩

theorem spanIn_comap_eq_singleton (i : K →ₐ[k] K') {y' : Subalgebra k K'} {T : Set K} {t₀ : K} (ht₀ : t₀ ∈ T) (h0 : t₀ ≠ 0)
    (h : ∀ f ∈ T, i f ∈ spanIn y' {i t₀}) : spanIn (y'.comap i) T = spanIn (y'.comap i) {t₀} := by
  have hi0 : i t₀ ≠ 0 := fun h' => h0 ((map_eq_zero_iff i i.toRingHom.injective).mp h')
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    intro f hf
    obtain ⟨c, hc, he⟩ := mem_spanIn_singleton.1 (h f hf)
    refine mem_spanIn_singleton.2 ⟨f / t₀, ?_, by rw [div_mul_cancel₀ _ h0]⟩
    show i (f / t₀) ∈ y'
    rw [map_div₀, he, mul_div_cancel_right₀ c hi0]
    exact hc
  · exact spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 (subset_spanIn _ _ ht₀))

theorem exists_isAffineChart_spanIn_singleton (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hπ : IsCoherentIdeal X π) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) (hP : IsPrincipalAt π R₀) :
    ∃ (A₀ : Subalgebra k K) (g : K), GlobalPresentations.IsAffineChart A₀ ∧ spec A₀ ⊆ X ∧ R₀ ∈ spec A₀ ∧ g ∈ A₀ ∧ g ≠ 0 ∧
      ∀ R ∈ spec A₀, π R = spanIn R {g} := by
  obtain ⟨A, hA, hR₀A, hAX⟩ := hV.pt hX hR₀
  obtain ⟨T, hTfin, hTA, ⟨f₁, hf₁T, hf₁0⟩, hπT⟩ := hπ A hA hAX
  obtain ⟨g₀, hg₀⟩ := hP
  have hloc : IsLocalSubalgebra R₀ := (hB.spec_iff.1 hR₀A).1
  have hT0 : spanIn R₀ T = spanIn R₀ {g₀} := (hπT R₀ hR₀A).symm.trans hg₀
  have hg₀0 : g₀ ≠ 0 := by
    rintro rfl
    have : f₁ ∈ spanIn R₀ {(0 : K)} := hT0 ▸ subset_spanIn R₀ T hf₁T
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.1 this
    exact hf₁0 (by rw [hc, mul_zero])
  obtain ⟨g, hgT, hg0, hTg⟩ := hB.gen_of_princ hloc hg₀0 hT0
  have hT'fin : ((fun t => t / g) '' T).Finite := hTfin.image _
  have hT'R : (fun t => t / g) '' T ⊆ R₀ := by
    rintro _ ⟨t, ht, rfl⟩
    have : t ∈ spanIn R₀ {g} := hTg ▸ subset_spanIn R₀ T ht
    obtain ⟨c, hc, he⟩ := mem_spanIn_singleton.1 this
    show t / g ∈ R₀
    rw [he, mul_div_cancel_right₀ _ hg0]; exact hc
  obtain ⟨f, hfA, hfu, hT'⟩ := hB.spread hR₀A hT'fin hT'R
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hA₀, hspec⟩ := hB.away_chart hA hfA hf0
  refine ⟨localizationAway A f, g, hA₀, ?_, ?_, Algebra.subset_adjoin (Or.inl (hTA hgT)), hg0, ?_⟩
  · rw [hspec]; rintro R ⟨hR, -⟩; exact hAX hR
  · rw [hspec]; exact ⟨hR₀A, hfu⟩
  · intro R hR
    have hRA : R ∈ spec A := by rw [hspec] at hR; exact hR.1
    rw [hπT R hRA]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset_spanIn
      intro t ht
      exact mem_spanIn_singleton.2 ⟨t / g, le_of_mem_spec hB hR (hT' ⟨t, ht, rfl⟩), by rw [div_mul_cancel₀ _ hg0]⟩
    · exact spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 (subset_spanIn _ _ hgT))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeBlowupLiesOver

end MonomialCubePullback
