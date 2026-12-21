module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGradingWalls

@[expose] public section

section LocalUnitsUnderMaps

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWalls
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

lemma isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : spanIn R {x} = spanIn R {y}) : IsUnitIn R (x / y) := by
  have h1 : x ∈ spanIn R {y} := by rw [← h]; exact Submodule.subset_span rfl
  have h2 : y ∈ spanIn R {x} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr, he⟩ := mem_spanIn_singleton.mp h1
  obtain ⟨s, hs, he'⟩ := mem_spanIn_singleton.mp h2
  refine ⟨?_, div_ne_zero hx hy, ?_⟩
  · have : x / y = r := by rw [he, mul_div_cancel_right₀ r hy]
    rw [this]; exact hr
  · have : (x / y)⁻¹ = s := by rw [inv_div, he', mul_div_cancel_right₀ s hx]
    rw [this]; exact hs

lemma spanIn_eq_spanIn_singleton_of_mem {R : Subalgebra k K} {S : Set K} {f : K} (hf : f ∈ S)
    (h : ∀ x ∈ S, x ∈ spanIn R {f}) : spanIn R S = spanIn R {f} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.mpr h
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hf))

lemma inj (i : K →ₐ[k] K') : Function.Injective i := i.toRingHom.injective

lemma apply_mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← inj i he]
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : IsUnitIn (R.map i) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn; rw [← map_inv₀, apply_mem_map_iff, apply_mem_map_iff, map_ne_zero]

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} : IsUnitIn (R'.comap i) x ↔ IsUnitIn R' (i x) := by
  unfold IsUnitIn; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

lemma dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates R' (R.map i)) : Dominates (R'.comap i) R := by
  refine ⟨fun x hx => id (h.1 ((apply_mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have : i x ∈ nonUnitsIn R' := h.2 ⟨(apply_mem_map_iff i).mpr hx, fun h' => hu ((isUnitIn_map_iff i).mp h')⟩
  exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mp h')⟩

lemma dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates (R'.comap i) R) : Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    exact id (h.1 hx)
  · rintro y ⟨hy, hu⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    have : x ∈ nonUnitsIn (R'.comap i) := h.2 ⟨hx, fun h' => hu ((isUnitIn_map_iff i).mpr h')⟩
    exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mpr h')⟩

lemma exists_generator_of_pullbackIdeal_eq_spanIn_singleton {k : Type u} [Field k] (hB : SubalgebraSpecProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {i : K →ₐ[k] K'} {X : BirationalSpace k K} {a : IdealSheaf k K} {R' : Subalgebra k K'} {f' : K'}
    (hl : BirationalSubalgebras.IsLocalSubalgebra R') (hf' : f' ≠ 0) (h : pullbackIdeal i X a R' = spanIn R' {f'}) :
    ∃ f : K, f ≠ 0 ∧ (∃ R ∈ X, Dominates R' (R.map i) ∧ f ∈ a R) ∧
      pullbackIdeal i X a R' = spanIn R' {i f} ∧ IsUnitIn R' (i f / f') := by
  unfold pullbackIdeal at h ⊢
  obtain ⟨t, ⟨R, hR, hd, f, hfa, rfl⟩, ht0, hts⟩ := hB.gen_of_princ hl hf' h
  have hf0 : f ≠ 0 := fun h0 => ht0 (by rw [h0, map_zero])
  exact ⟨f, hf0, ⟨R, hR, hd, hfa⟩, hts, isUnitIn_div_of_spanIn_eq ht0 hf' (hts.symm.trans h)⟩

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalSubalgebras.IsLocalSubalgebra R') : BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · exact Or.inl ((isUnitIn_comap_iff i).mpr h1)
  · right
    apply (isUnitIn_comap_iff i).mpr
    rwa [map_sub, map_one]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWalls

end LocalUnitsUnderMaps

section HomogeneousElements

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R'' : Subalgebra k K'} {S : Set K}
    (hR : R ≤ R''.comap i) : spanIn R'' (i '' spanIn R S) = spanIn R'' (i '' S) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have ha : i (a : K) ∈ R'' := hR a.2
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have := Submodule.smul_mem (Submodule.span R'' (i '' S)) (⟨i a, ha⟩ : R'') hx
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨x, Submodule.subset_span hx, rfl⟩

lemma pullbackIdeal_eq_spanIn_image (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {D : Subalgebra k K} (hDX : spec D ⊆ X) {J : IdealSheaf k K} {S : Set K} (hJ : ∀ R ∈ spec D, J R = spanIn R S)
    {R'' : Subalgebra k K'} (hl : BirationalSubalgebras.IsLocalSubalgebra R'') (hD : D ≤ R''.comap i) :
    pullbackIdeal i X J R'' = spanIn R'' (i '' S) := by
  have hS0 : BirationalSubalgebras.IsLocalSubalgebra (R''.comap i) := isLocalSubalgebra_comap i hl
  obtain ⟨R3, ⟨hCentreMem, hdom⟩, -⟩ := hB.centre hS0 hD
  have hset : {g | ∃ R ∈ X, Dominates R'' (R.map i) ∧ ∃ f ∈ J R, g = i f} = i '' (J R3) := by
    ext g
    constructor
    · rintro ⟨R, hR, hd, f, hf, rfl⟩
      have := hV.dom_eq hX hR (hDX hCentreMem) hS0 (dominates_comap_of_dominates_map i hd) hdom
      subst this
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨R3, hDX hCentreMem, dominates_map_of_dominates_comap i hdom, f, hf, rfl⟩
  unfold pullbackIdeal
  rw [hset, hJ R3 hCentreMem]
  exact spanIn_image_spanIn i hdom.1

lemma spanIn_image_eq_spanIn_singleton (i : K →ₐ[k] K') {R'' : Subalgebra k K'} {S : Set K} {s : K} (hs : s ∈ S)
    (h : ∀ x ∈ S, i x / i s ∈ R'') (h0 : i s ≠ 0) : spanIn R'' (i '' S) = spanIn R'' {i s} := by
  refine spanIn_eq_spanIn_singleton_of_mem ⟨s, hs, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_spanIn_singleton.mpr ⟨_, h x hx, (div_mul_cancel₀ _ h0).symm⟩

lemma div_mem_of_mem_spanIn_singleton {R'' : Subalgebra k K'} {x f : K'} (hf : f ≠ 0) (h : x ∈ spanIn R'' {f}) : x / f ∈ R'' := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp h
  rwa [mul_div_cancel_right₀ r hf]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

lemma isHomogeneous_mul {x y : K} (hx : BirationalSubalgebras.IsHomogeneous G x) (hy : BirationalSubalgebras.IsHomogeneous G y) : BirationalSubalgebras.IsHomogeneous G (x * y) := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨l', hl'⟩ := hy
  exact ⟨l + l', G.mul l l' x y hl hl'⟩

lemma isHomogeneous_inv {x : K} (hx : BirationalSubalgebras.IsHomogeneous G x) : BirationalSubalgebras.IsHomogeneous G x⁻¹ := by
  obtain ⟨l, hl⟩ := hx
  exact ⟨-l, G.inv l x hl⟩

lemma isHomogeneous_div {x y : K} (hx : BirationalSubalgebras.IsHomogeneous G x) (hy : BirationalSubalgebras.IsHomogeneous G y) : BirationalSubalgebras.IsHomogeneous G (x / y) := by
  rw [div_eq_mul_inv]
  exact isHomogeneous_mul G hx (isHomogeneous_inv G hy)

lemma isHomogeneous_pow {x : K} (hx : BirationalSubalgebras.IsHomogeneous G x) (n : ℕ) : BirationalSubalgebras.IsHomogeneous G (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨0, G.one⟩
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul G ih hx

lemma isGradedSubalgebra_bot : G.IsGradedSubalgebra (⊥ : Subalgebra k K) := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra k K) := hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx'
  apply Submodule.mem_iSup_of_mem 0
  refine ⟨?_, hx⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c G.one
end

section
variable {k : Type u} [Field k]

lemma isHomogeneous_apply_of_isCubeOneVariable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeOneVariable A B i μ N) {x : A.K}
    (hx : BirationalSubalgebras.IsHomogeneous A.F.G x) : BirationalSubalgebras.IsHomogeneous B.F.G (i x) := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨l, hl⟩ := hx
  have := hσ l (fun _ => 0) x hl
  simp only [zpow_zero, Finset.prod_const_one, mul_one] at this
  exact ⟨_, this⟩

lemma isHomogeneous_variable_of_isCubeOneVariable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeOneVariable A B i μ N) :
    BirationalSubalgebras.IsHomogeneous B.F.G μ := by
  obtain ⟨σ, hσ⟩ := hc.wt
  have := hσ 0 (fun _ => 1) 1 A.F.G.one
  simp only [zpow_one, map_one, one_mul, Finset.univ_unique, Finset.prod_singleton] at this
  exact ⟨_, this⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWalls

end HomogeneousElements

section WallOpenInvariance

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k]

lemma exists_generator_in_set_of_pullbackIdeal_eq_spanIn (hB : SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {D : Subalgebra k K} (hDX : spec D ⊆ X) {J : IdealSheaf k K}
    {S : Set K} (hJ : ∀ R ∈ spec D, J R = spanIn R S) {R' : Subalgebra k K'} (hl : BirationalSubalgebras.IsLocalSubalgebra R')
    (hD : D ≤ R'.comap i) {f' : K'} (hf' : f' ≠ 0) (h : pullbackIdeal i X J R' = spanIn R' {f'}) :
    ∃ s ∈ S, i s ≠ 0 ∧ (∀ x ∈ S, i x / i s ∈ R') ∧ IsUnitIn R' (i s / f') := by
  rw [pullbackIdeal_eq_spanIn_image hB hV i hX hDX hJ hl hD] at h
  obtain ⟨t, ⟨s, hs, rfl⟩, ht0, hts⟩ := hB.gen_of_princ hl hf' h
  refine ⟨s, hs, ht0, fun x hx => div_mem_of_mem_spanIn_singleton ht0 ?_, isUnitIn_div_of_spanIn_eq ht0 hf' (hts.symm.trans h)⟩
  rw [← hts]
  exact Submodule.subset_span ⟨x, hx, rfl⟩
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_invariant_isAffineChart_subset_wall (hB : SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hG : GradedSubalgebraProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (ha : A.IsStable a) (hb : A.IsStable b) (hΞ : B.IsStable Ξ)
    {R' : Subalgebra k B.K} (hR' : R' ∈ wall A B i μ M a b Ξ) :
    ∃ E : Subalgebra k B.K, GlobalPresentations.IsAffineChart E ∧ B.F.G.IsGradedSubalgebra E ∧ R' ∈ spec E ∧ spec E ⊆ wall A B i μ M a b Ξ := by
  obtain ⟨hnbl, f', g', hfa, hgb, hu'⟩ := hR'
  have hAX : IsNormalSeparatedVariety A.space := A.F.var
  have hBX : IsNormalSeparatedVariety B.space := B.F.var
  have hf'0 : f' ≠ 0 := by intro h0; apply hu'.2.1; rw [h0, div_zero]
  have hg'0 : g' ≠ 0 := by intro h0; apply hu'.2.1; rw [h0, mul_zero, zero_div]
  obtain ⟨E0, hE0c, hE0i, hR'E0, hE0sub⟩ :=
    (hN.var hBX hΞ.1.1).2.2.2 B.F.G B.F.inv hΞ.1.2.1 R' hnbl
  have hl : BirationalSubalgebras.IsLocalSubalgebra R' := (hB.spec_iff.mp hR'E0).1
  obtain ⟨f0, -, ⟨R, hRX, hdR, -⟩, -, -⟩ := exists_generator_of_pullbackIdeal_eq_spanIn_singleton hB hl hf'0 hfa
  obtain ⟨D, hDc, hDi, hRD, hDX⟩ := A.F.inv R hRX
  have hDR' : D ≤ R'.comap i := fun x hx => (dominates_comap_of_dominates_map i hdR).1 ((hB.spec_iff.mp hRD).2.1 hx)
  obtain ⟨Sa, hSaf, ⟨-, hSa⟩, hSah, -, -⟩ := hI.inv_fin ha.1.1 ha.1.2.1 hDc hDi hDX
  obtain ⟨Sb, hSbf, ⟨-, hSb⟩, hSbh, -, -⟩ := hI.inv_fin hb.1.1 hb.1.2.1 hDc hDi hDX
  obtain ⟨Gs, hGsf, hGsh, hDeq⟩ := hG.gens hDi hDc.1
  obtain ⟨sa, hsa, hsa0, hsaq, hua⟩ := exists_generator_in_set_of_pullbackIdeal_eq_spanIn hB hV i hAX hDX hSa hl hDR' hf'0 hfa
  obtain ⟨sb, hsb, hsb0, hsbq, hub⟩ := exists_generator_in_set_of_pullbackIdeal_eq_spanIn hB hV i hAX hDX hSb hl hDR' hg'0 hgb
  set u := μ ^ M * i sb / i sa with hu
  have hU : IsUnitIn R' u := by
    have : u = (μ ^ M * g' / f') * (i sb / g') * (i sa / f')⁻¹ := by
      rw [hu]; field_simp
    rw [this]
    exact isUnitIn_mul (isUnitIn_mul hu' hub) (isUnitIn_inv hua)
  let T : Set B.K := i '' Gs ∪ (fun x => i x / i sa) '' Sa ∪ (fun x => i x / i sb) '' Sb ∪ {u, u⁻¹}
  have hTf : T.Finite :=
    (((hGsf.image _).union (hSaf.image _)).union (hSbf.image _)).union ((Set.finite_singleton _).insert _)
  have hGsD : ∀ x ∈ Gs, x ∈ D := fun x hx => by rw [hDeq]; exact Algebra.subset_adjoin hx
  have hTR : T ⊆ R' := by
    rintro x (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hDR' (hGsD y hy)
    · exact hsaq y hy
    · exact hsbq y hy
    · rcases hx with rfl | rfl
      · exact hU.1
      · exact hU.2.2
  have hAh : ∀ x, BirationalSubalgebras.IsHomogeneous A.F.G x → BirationalSubalgebras.IsHomogeneous B.F.G (i x) := fun x hx => isHomogeneous_apply_of_isCubeOneVariable hc hx
  have hsah := hAh sa (hSah sa hsa)
  have hsbh := hAh sb (hSbh sb hsb)
  have huh : BirationalSubalgebras.IsHomogeneous B.F.G u := isHomogeneous_div _ (isHomogeneous_mul _ (isHomogeneous_pow _ (isHomogeneous_variable_of_isCubeOneVariable hc) M) hsbh) hsah
  have hTh : ∀ x ∈ T, BirationalSubalgebras.IsHomogeneous B.F.G x := by
    rintro x (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hAh y (hGsh y hy)
    · exact isHomogeneous_div _ (hAh y (hSah y hy)) hsah
    · exact isHomogeneous_div _ (hAh y (hSbh y hy)) hsbh
    · rcases hx with rfl | rfl
      · exact huh
      · exact isHomogeneous_inv _ huh
  have hBi : B.F.G.IsGradedSubalgebra (Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ T)) :=
    hG.adjoin (isGradedSubalgebra_bot _) hTh
  have hBeq : Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ T) = Algebra.adjoin k T := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k B.K) ≤ _) hx)
        Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  have hBfg : (Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ T)).FG := by
    rw [hBeq]
    exact ⟨hTf.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hBle : Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ T) ≤ R' :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k B.K) ≤ R') hx) hTR)
  obtain ⟨h, hhE, hhh, hhU, hBa⟩ := hG.spread hE0i hBi hBfg hR'E0 hBle
  have hTa : T ⊆ localizationAway E0 h := fun x hx => hBa (Algebra.subset_adjoin (Set.mem_union_right _ hx))
  obtain ⟨hac, hspec⟩ := hB.away_chart hE0c hhE hhU.2.1
  refine ⟨localizationAway E0 h, hac,
    hG.adjoin hE0i (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact isHomogeneous_inv _ hhh),
    by rw [hspec]; exact ⟨hR'E0, hhU⟩, ?_⟩
  intro R'' hR''
  have hR''a : localizationAway E0 h ≤ R'' := (hB.spec_iff.mp hR'').2.1
  rw [hspec] at hR''
  obtain ⟨hR''E0, -⟩ := hR''
  have hl'' : BirationalSubalgebras.IsLocalSubalgebra R'' := (hB.spec_iff.mp hR''E0).1
  have hT'' : ∀ x ∈ T, x ∈ R'' := fun x hx => hR''a (hTa hx)
  have hD'' : D ≤ R''.comap i := by
    rw [hDeq]
    exact Algebra.adjoin_le
      (fun x hx => show i x ∈ R'' from hT'' _ (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
  refine ⟨hE0sub hR''E0, i sa, i sb, ?_, ?_, ?_⟩
  · exact (pullbackIdeal_eq_spanIn_image hB hV i hAX hDX hSa hl'' hD'').trans
      (spanIn_image_eq_spanIn_singleton i hsa (fun x hx => hT'' _ (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))) hsa0)
  · exact (pullbackIdeal_eq_spanIn_image hB hV i hAX hDX hSb hl'' hD'').trans
      (spanIn_image_eq_spanIn_singleton i hsb (fun x hx => hT'' _ (Or.inl (Or.inr ⟨x, hx, rfl⟩))) hsb0)
  · exact ⟨hT'' u (Or.inr (Or.inl rfl)), hU.2.1, hT'' u⁻¹ (Or.inr (Or.inr rfl))⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWalls

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallIsOpenInvariant (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hG : BirationalSubalgebras.GradedSubalgebraProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) :
    WallIsOpenInvariant k := by
  intro A B i μ N M a b Ξ hc _ ha hb hΞ
  have key := fun R' (h : R' ∈ wall A B i μ M a b Ξ) => CubeWalls.exists_invariant_isAffineChart_subset_wall hB hV hG hI hN hc ha hb hΞ h
  refine ⟨⟨fun R h => h.1, fun R h => ?_⟩, fun R h => key R h⟩
  obtain ⟨E, hE, -, hRE, hEs⟩ := key R h
  exact ⟨E, hE, hRE, hEs⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end WallOpenInvariance
