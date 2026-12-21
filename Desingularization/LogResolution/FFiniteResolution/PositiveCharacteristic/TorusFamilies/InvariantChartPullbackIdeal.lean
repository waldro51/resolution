import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions

section DominatesNonUnits

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePreimageOpenInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_trans {R'' R' R : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem apply_mem_nonUnitsIn_of_dominates (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (hd : Dominates z (y.map i))
    {f : K} (hf : f ∈ nonUnitsIn y) : i f ∈ nonUnitsIn z := by
  apply hd.2
  refine ⟨⟨f, hf.1, rfl⟩, ?_⟩
  rintro ⟨-, hne, hinv⟩
  apply hf.2
  obtain ⟨g, hg, hgi⟩ := hinv
  have hf0 : f ≠ 0 := by
    intro h0; apply hne; simp [h0]
  refine ⟨hf.1, hf0, ?_⟩
  have : g = f⁻¹ := by
    apply i.toRingHom.injective
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
    exact hgi
  exact this ▸ hg

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {z : Subalgebra k K'} (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap i) := by
  intro x hx
  have hx' : i x ∈ z := hx
  rcases hz (i x) hx' with h | h
  · left
    refine ⟨hx, fun h0 => h.2.1 (by simp [h0]), ?_⟩
    show i x⁻¹ ∈ z
    rw [map_inv₀]; exact h.2.2
  · right
    refine ⟨(z.comap i).sub_mem (z.comap i).one_mem hx,
      fun h0 => h.2.1 (by rw [← map_one i, ← map_sub, h0, map_zero]), ?_⟩
    show i (1 - x)⁻¹ ∈ z
    rw [map_inv₀, map_sub, map_one]; exact h.2.2

theorem dominates_comap (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (hd : Dominates z (y.map i)) :
    Dominates (z.comap i) y := by
  refine ⟨fun x hx => hd.1 ⟨x, hx, rfl⟩, fun f hf => ?_⟩
  have h := apply_mem_nonUnitsIn_of_dominates i hd hf
  refine ⟨h.1, ?_⟩
  rintro ⟨-, hne, hinv⟩
  apply h.2
  refine ⟨h.1, fun h0 => hne (i.toRingHom.injective (by simpa using h0)), ?_⟩
  have : i f⁻¹ ∈ z := hinv
  rwa [map_inv₀] at this

theorem apply_mem_of_dominates (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (hd : Dominates z (y.map i))
    {x : K} (hx : x ∈ y) : i x ∈ z :=
  hd.1 ⟨x, hx, rfl⟩

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (hle : ∀ x ∈ y, i x ∈ z)
    (S : Set K) : spanIn z (i '' spanIn y S) = spanIn z (i '' S) := by
  apply Set.Subset.antisymm
  · unfold spanIn
    refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span y S at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a x _ hx =>
      have hax : i (a • x) = (⟨i a, hle a a.2⟩ : z) • i x := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
      rw [hax]; exact Submodule.smul_mem _ _ hx
  · unfold spanIn
    refine SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Submodule.subset_span hx, rfl⟩

theorem isGradedSubalgebra_bot {j : ℕ} (G : TorusGrading k K' j) : G.IsGradedSubalgebra ⊥ := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra k K') := hx
  rw [Algebra.mem_bot] at hx'
  obtain ⟨c, rfl⟩ := hx'
  have h1 : algebraMap k K' c ∈ G.pc 0 ⊓ Subalgebra.toSubmodule (⊥ : Subalgebra k K') := by
    refine ⟨?_, Subalgebra.algebraMap_mem _ c⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c G.one
  exact Submodule.mem_iSup_of_mem (0 : Fin j → ℤ) h1

theorem adjoin_bot_union (S : Set K') :
    Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪ S) = Algebra.adjoin k S := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · intro x hx; exact (bot_le : (⊥ : Subalgebra k K') ≤ Algebra.adjoin k S) hx
    · exact Algebra.subset_adjoin
  · exact Algebra.adjoin_mono Set.subset_union_right

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePreimageOpenInvariant

end DominatesNonUnits

section InvariantChartPullbackIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePreimageOpenInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.mp h).2.1

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {z : Subalgebra k K}
    (hz : z ∈ W) : IsLocalSubalgebra z := by
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW hz
  exact (hB.pt ⟨A, hA, hzA⟩).1

theorem eq_of_dominates (hV : VarietyProperties k) (i : K →ₐ[k] K') {Y : BirationalSpace k K} (hY : IsNormalSeparatedVariety Y) {z : Subalgebra k K'}
    (hz : IsLocalSubalgebra z) {y y₁ : Subalgebra k K} (hy : y ∈ Y) (hy₁ : y₁ ∈ Y) (hd : Dominates z (y.map i))
    (hd₁ : Dominates z (y₁.map i)) : y₁ = y :=
  hV.dom_eq hY hy₁ hy (isLocalSubalgebra_comap i hz) (dominates_comap i hd₁) (dominates_comap i hd)

theorem pullbackIdeal_eq_spanIn_image (hV : VarietyProperties k) (i : K →ₐ[k] K') {Y : BirationalSpace k K} (hY : IsNormalSeparatedVariety Y) (I : IdealSheaf k K)
    {z : Subalgebra k K'} (hz : IsLocalSubalgebra z) {y : Subalgebra k K} (hy : y ∈ Y) (hd : Dominates z (y.map i)) :
    pullbackIdeal i Y I z = spanIn z (i '' I y) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, hdR, f, hf, rfl⟩
    rw [eq_of_dominates hV i hY hz hy hR hd hdR] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨y, hy, hd, f, hf, rfl⟩

theorem exists_invariantChart_isGeneratedOn_pullbackIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hG : GradedSubalgebraProperties k) (hI : IdealSheafProperties k) (i : K →ₐ[k] K')
    {j j' : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' j'} {Y : BirationalSpace k K} {W' : BirationalSpace k K'} {I : IdealSheaf k K}
    (hY : IsNormalSeparatedVariety Y) (hW : IsNormalSeparatedVariety W') (hYi : G.IsCoveredByGradedCharts Y) (hWi : G'.IsCoveredByGradedCharts W') (hIi : IsCoherentIdeal Y I)
    (hII : G.IsHomogeneousIdeal Y I) (hhom : ∀ f, IsHomogeneous G f → IsHomogeneous G' (i f))
    (hdom : ∀ z ∈ W', ∃ y ∈ Y, Dominates z (y.map i)) :
    ∀ z ∈ W', ∃ (A : Subalgebra k K') (S : Set K'), GlobalPresentations.IsAffineChart A ∧ G'.IsGradedSubalgebra A ∧ z ∈ spec A ∧ spec A ⊆ W' ∧ IsGeneratedOn A (pullbackIdeal i Y I) S ∧
      (∀ f ∈ S, IsHomogeneous G' f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  intro z hz
  obtain ⟨y, hy, hdy⟩ := hdom z hz
  obtain ⟨C, hC, hCi, hyC, hCY⟩ := hYi y hy
  obtain ⟨S₀, -, hgen, hShom, hS0, hSne⟩ := hI.inv_fin hIi hII hC hCi hCY
  obtain ⟨T₀, hT₀f, hT₀h, hCT⟩ := hG.gens hCi hC.1
  obtain ⟨A₀, hA₀, hA₀i, hzA₀, hA₀W⟩ := hWi z hz
  set B₀ : Subalgebra k K' := Algebra.adjoin k (i '' T₀) with hB₀
  have hB₀i : G'.IsGradedSubalgebra B₀ := by
    have := hG.adjoin (isGradedSubalgebra_bot G') (S := i '' T₀) (by rintro _ ⟨t, ht, rfl⟩; exact hhom t (hT₀h t ht))
    rwa [adjoin_bot_union] at this
  have hB₀fg : B₀.FG := by
    classical
    refine ⟨(hT₀f.image i).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
  have hCy : C ≤ y := le_of_mem_spec hB hyC
  have hCmap : C.map i = B₀ := by
    rw [hCT, AlgHom.map_adjoin]
  have hB₀z : B₀ ≤ z := by
    rw [← hCmap]
    rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_of_dominates i hdy (hCy hx)
  obtain ⟨f, hfA, hfh, hfU, hB₀A⟩ := hG.spread hA₀i hB₀i hB₀fg hzA₀ hB₀z
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hAc, hAspec⟩ := hB.away_chart hA₀ hfA hf0
  have hAsub : spec (localizationAway A₀ f) ⊆ W' := by
    rw [hAspec]; exact fun R hR => hA₀W hR.1
  have hCA : ∀ x ∈ C, i x ∈ localizationAway A₀ f := fun x hx => hB₀A (hCmap ▸ ⟨x, hx, rfl⟩)
  refine ⟨localizationAway A₀ f, i '' S₀, hAc, ?_, ?_, hAsub, ⟨?_, ?_⟩, ?_, ?_, hSne.image i⟩
  · have hfi : IsHomogeneous G' f⁻¹ := by
      obtain ⟨l, hl⟩ := hfh; exact ⟨-l, G'.inv l f hl⟩
    exact hG.adjoin hA₀i (S := {f⁻¹}) (by rintro g rfl; exact hfi)
  · rw [hAspec]; exact ⟨hzA₀, hfU⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hCA s (hgen.1 hs)
  · intro R hR
    have hRW := hAsub hR
    have hRl := isLocalSubalgebra_of_mem hB hV hW hRW
    have hAR : localizationAway A₀ f ≤ R := le_of_mem_spec hB hR
    have hCR : C ≤ R.comap i := fun x hx => hAR (hCA x hx)
    obtain ⟨y₁, ⟨hy₁C, hdy₁⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hRl) hCR
    obtain ⟨yR, hyR, hdyR⟩ := hdom R hRW
    have hy₁Y : y₁ ∈ Y := hCY hy₁C
    have heq : y₁ = yR :=
      hV.dom_eq hY hy₁Y hyR (isLocalSubalgebra_comap i hRl) hdy₁ (dominates_comap i hdyR)
    subst heq
    rw [pullbackIdeal_eq_spanIn_image hV i hY I hRl hy₁Y hdyR, hgen.2 y₁ hy₁C]
    exact spanIn_image_spanIn i (fun x hx => hdyR.1 ⟨x, hx, rfl⟩) S₀
  · rintro _ ⟨s, hs, rfl⟩; exact hhom s (hShom s hs)
  · rintro _ ⟨s, hs, rfl⟩ h0
    exact hS0 s hs (i.toRingHom.injective (by simpa using h0))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePreimageOpenInvariant

end InvariantChartPullbackIdeal
