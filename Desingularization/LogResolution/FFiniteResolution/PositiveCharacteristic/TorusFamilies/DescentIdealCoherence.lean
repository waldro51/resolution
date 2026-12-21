module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightInvarianceOfNormalizedAdjunction
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

section SpectrumDomination

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coe_span_pow_subset_of_le_of_subset {R R' : Subalgebra k K} {X Y : Set K} (h : R ≤ R') (hXY : X ⊆ Y) (n : ℕ) :
    ((Submodule.span R X ^ n : Submodule R K) : Set K) ⊆ ((Submodule.span R' Y ^ n : Submodule R' K) : Set K) := by
  rw [Submodule.span_pow, Submodule.span_pow]
  intro x hx
  exact spanIn_mono (Set.pow_subset_pow_left hXY) (spanIn_subset_of_le (S := X ^ n) h hx)

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ne_zero_of_isCubeOneVariable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeOneVariable A B i μ N) : μ ≠ 0 := by
  intro h
  have ht : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  rw [h] at ht
  exact ht isAlgebraic_zero

theorem exists_dominates_of_mem_spec_normalizedAdjoinUnitAndElem (hB : SubalgebraSpecProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M) {D : Subalgebra k A.K} {f g : A.K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hDU : spec D ⊆ quotientOpen A N M a b) (hDa : ∀ R ∈ spec D, pullback A.space a R = spanIn R {f})
    (hDb : ∀ R ∈ spec D, pullback A.space b R = spanIn R {g})
    (hE : GlobalPresentations.IsAffineChart (normalizedAdjoinUnitAndElem i D (μ ^ M * i (g / f)) μ)) :
    ∀ R' ∈ spec (normalizedAdjoinUnitAndElem i D (μ ^ M * i (g / f)) μ), ∃ Rc ∈ B.space, Dominates R' Rc := by
  intro R' hR'
  set w := μ ^ M * i (g / f) with hw
  set E := normalizedAdjoinUnitAndElem i D w μ
  have hμ0 : μ ≠ 0 := ne_zero_of_isCubeOneVariable hc
  obtain ⟨hR'loc, hER'⟩ := hB.spec_iff.mp hR'
  have hR'n : BirationalSubalgebras.IsNormal R' := (hB.pt ⟨E, hE, hR'⟩).2.1
  set R'' := R'.comap i
  have hDR'' : D ≤ R'' := fun d hd => hER'.1 (map_mem_normalizedAdjoinUnitAndElem i D w μ hd)
  obtain ⟨R₁, ⟨hR₁, hdom₁⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hR'loc) hDR''
  have hU := hDU hR₁
  obtain ⟨Rx, hRx, j, -, -, affineChart, -, -, hdomx⟩ := hU.1
  have hdomRx : Dominates R'' Rx := dominates_trans hdom₁ hdomx
  have hwR : w⁻¹ ∈ R' := hER'.1 (inv_unit_mem_normalizedAdjoinUnitAndElem i D w μ)
  have hμR : μ ∈ R' := hER'.1 (elem_mem_normalizedAdjoinUnitAndElem i D w μ)
  have key : ∀ p ∈ powIdeal A.F.π N Rx, i p / μ ∈ R' := by
    intro p hp
    apply mem_of_pow_mem_of_isNormal hR'n hM
    have hπ : A.F.π Rx ⊆ A.boundaryIdeal R₁ := fun q hq => subset_spanIn _ _ ⟨Rx, hRx, hdomx, hq⟩
    have hp1 : p ∈ ((Submodule.span R₁ (A.boundaryIdeal R₁) ^ N : Submodule R₁ A.K) : Set A.K) :=
      coe_span_pow_subset_of_le_of_subset hdomx.1 hπ N hp
    have hp2 : p ^ M ∈ powIdeal A.boundaryIdeal (N * M) R₁ := by
      show p ^ M ∈ ((Submodule.span R₁ (A.boundaryIdeal R₁) ^ (N * M) : Submodule R₁ A.K) : Set A.K)
      rw [pow_mul]; exact Submodule.pow_mem_pow _ hp1 M
    have hg1 : g ∈ pullback A.space b R₁ := by rw [hDb R₁ hR₁]; exact subset_spanIn _ _ rfl
    have hpg : p ^ M * g ∈ pullback A.space a R₁ := hU.2.2 (subset_spanIn _ _ ⟨_, hp2, g, hg1, rfl⟩)
    rw [hDa R₁ hR₁, mem_spanIn_singleton] at hpg
    obtain ⟨r, hr, hpr⟩ := hpg
    have hir : i r ∈ R' := hdom₁.1 hr
    have e : (i p / μ) ^ M = w⁻¹ * i r := by
      have h2 := congrArg i hpr
      simp only [map_mul, map_pow] at h2
      have hif : i f ≠ 0 := (map_ne_zero i).2 hf
      have hig : i g ≠ 0 := (map_ne_zero i).2 hg
      rw [div_pow, hw, map_div₀]
      field_simp
      linear_combination h2
    rw [e]; exact mul_mem hwR hir
  have hC : GlobalPresentations.normalization (Algebra.adjoin k ((Rx.map i : Set B.K) ∪ Set.range (fun _ : Unit => μ) ∪
      ⋃ a : Unit, (fun f => i f / (fun _ : Unit => μ) a) '' powIdeal A.F.π ((fun _ : Unit => N) a) Rx)) ≤ R' := by
    apply normalization_le_of_isNormal hB hR'n
    apply Algebra.adjoin_le
    rintro x ((hx | ⟨_, rfl⟩) | hx)
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hdomRx.1 hy
    · exact hμR
    · obtain ⟨_, ⟨_, rfl⟩, hx⟩ := hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact key p hp
  obtain ⟨Rc, ⟨hRc, hdomc⟩, -⟩ := hB.centre hR'loc hC
  refine ⟨Rc, ?_, hdomc⟩
  show Rc ∈ B.F.X
  rw [hc.X_eq]
  have hmapRc : Rx.map i ≤ Rc := by
    intro x hx
    apply (hB.spec_iff.mp hRc).2.1
    apply le_normalization
    apply Algebra.subset_adjoin
    exact Or.inl (Or.inl hx)
  refine ⟨Rx, hRx, ⟨hmapRc, ?_⟩, hRc⟩
  · rintro x ⟨hx, hxu⟩
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    have hRcx : i y ∈ Rc := hmapRc hx
    refine ⟨hRcx, fun hu => hxu ?_⟩
    have hu' : IsUnitIn R'' y := isUnitIn_comap_of_isUnitIn_map i (isUnitIn_of_le hdomc.1 hu)
    have hyU : IsUnitIn Rx y := by
      by_contra hn
      exact (hdomRx.2 ⟨hy, hn⟩).2 hu'
    refine ⟨hx, hu.2.1, ?_⟩
    rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨_, hyU.2.2, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end SpectrumDomination

section HomogeneousPullbackGenerators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pow_subset_of_subset {E : Subalgebra k K} {S : Set K} (h : S ⊆ E) : ∀ n : ℕ, S ^ n ⊆ E
  | 0 => by
    rw [pow_zero]
    intro x hx
    rw [Set.mem_one] at hx
    rw [hx]
    exact one_mem _
  | n + 1 => by
    rw [pow_succ]
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact mul_mem (pow_subset_of_subset h n ha) (h hb)

theorem isOpenIn_spec_of_isAffineChart {E : Subalgebra k K} (hE : GlobalPresentations.IsAffineChart E) : IsOpenIn (spec E) (spec E) :=
  ⟨subset_rfl, fun _ hR => ⟨E, hE, hR, subset_rfl⟩⟩

theorem powIdeal_eq_spanIn_pow {J : IdealSheaf k K} {O : Subalgebra k K} {S : Set K} (h : J O = spanIn O S) (M : ℕ) :
    powIdeal J M O = spanIn O (S ^ M) := by
  show ((Submodule.span O (J O) ^ M : Submodule O K) : Set K) = _
  rw [h]
  show ((Submodule.span O ((Submodule.span O S : Submodule O K) : Set K) ^ M : Submodule O K) : Set K) = _
  rw [Submodule.span_eq, Submodule.span_pow]
  rfl

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_finite_homogeneous_isGeneratedOn_pullback (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {Ξ : IdealSheaf k B.K}
    {G : TorusGrading k B.K 1} (hG : ∀ l, (G.pc l : Set B.K) = {x | HasWeight i μ (l 0) x})
    (hG2 : ∀ L (x : B.K), x ∈ B.F.G.pc L → ∃ e : ℤ, HasWeight i μ e x) (hΞ : B.IsStable Ξ)
    {E : Subalgebra k B.K} (hE : GlobalPresentations.IsAffineChart E) (hEi : G.IsGradedSubalgebra E)
    (hover : ∀ R' ∈ spec E, ∃ Rc ∈ B.space, Dominates R' Rc) :
    ∃ S : Set B.K, S.Finite ∧ IsGeneratedOn E (pullback B.space Ξ) S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  have hconv : ∀ L x, x ∈ B.F.G.pc L → ∃ l, x ∈ G.pc l := fun L x hx => by
    obtain ⟨e, he⟩ := hG2 L x hx
    exact ⟨fun _ => e, (mem_component_iff_hasWeight hG).2 he⟩
  have hsp : G.IsCoveredByGradedCharts B.space := fun R hR => by
    obtain ⟨affineChart, h1, h2, h3, h4⟩ := B.F.inv R hR
    exact ⟨affineChart, h1, isGradedSubalgebra_of_isGradedSubalgebra_of_refines hconv h2, h3, h4⟩
  have hsE : G.IsCoveredByGradedCharts (spec E) := fun R hR => ⟨E, hE, hEi, hR, subset_rfl⟩
  have hiX : G.IsHomogeneousIdeal B.space Ξ := by
    apply hI.inv_loc
    intro R hR
    obtain ⟨affineChart, h1, h2, h3, h4⟩ := B.F.inv R hR
    obtain ⟨S, hSA, hSh, hSg⟩ := hΞ.1.2.1 affineChart h1 h2 h4
    refine ⟨affineChart, S, h1, isGradedSubalgebra_of_isGradedSubalgebra_of_refines hconv h2, h3, ⟨hSA, hSg⟩, fun f hf => ?_⟩
    obtain ⟨L, hL⟩ := hSh f hf
    exact ⟨_, (hconv L f hL).choose_spec⟩
  obtain ⟨h1, -, h3⟩ := hI.pull_idl (W := B.space) (W' := spec E) (J := Ξ) B.F.var (isOpenIn_spec_of_isAffineChart hE) hover hΞ.1.1
  exact hI.inv_fin h1 (h3 G hsp hsE hiX) hE hEi subset_rfl

theorem powIdeal_pullback_eq_spanIn_pow_of_isValuationSubalgebra (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) {B : LocalizedFrame k} {Ξ : IdealSheaf k B.K} {E : Subalgebra k B.K}
    (hover : ∀ R' ∈ spec E, ∃ Rc ∈ B.space, Dominates R' Rc) {S : Set B.K} (hS : IsGeneratedOn E (pullback B.space Ξ) S)
    (M : ℕ) {O : Subalgebra k B.K} (hO : IsValuationSubalgebra O) (hEO : E ≤ O) :
    powIdeal (pullback B.space Ξ) M O = spanIn O (S ^ M) := by
  apply powIdeal_eq_spanIn_pow
  have hOl : IsLocalSubalgebra O := (hB.val hO).1
  obtain ⟨R', ⟨hR', hdom⟩, -⟩ := hB.centre hOl hEO
  obtain ⟨Rc, hRc, hdomc⟩ := hover R' hR'
  have hR'l : IsLocalSubalgebra R' := (hB.spec_iff.mp hR').1
  have h1 := hI.pull_at (J := Ξ) B.F.var hRc hOl (dominates_trans hdom hdomc)
  have h2 := hI.pull_at (J := Ξ) B.F.var hRc hR'l hdomc
  rw [h1, ← spanIn_spanIn_of_le (R := R') hdom.1, ← h2, hS.2 R' hR', spanIn_spanIn_of_le hdom.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end HomogeneousPullbackGenerators

section IntegralClosurePowers

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open scoped Pointwise
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_image_spanIn_singleton (i : K →ₐ[k] K') (φ : K → K') (x : K) {R₀ : Subalgebra k K} {O : Subalgebra k K'}
    (hR : ∀ r ∈ R₀, i r ∈ O) (hφ : ∀ r, φ (r * x) = i r * φ x) :
    spanIn O (φ '' spanIn R₀ {x}) = spanIn O {φ x} := by
  apply Set.Subset.antisymm
  · apply spanIn_le
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hy
    rw [hφ]; exact mul_mem_spanIn (hR r hr) (subset_spanIn _ _ rfl)
  · apply spanIn_mono
    rintro _ rfl
    exact ⟨x, mem_spanIn_singleton.2 ⟨1, one_mem _, (one_mul x).symm⟩, rfl⟩

theorem spanIn_singleton_unit_mul {O : Subalgebra k K} {v y : K} (hv : IsUnitIn O v) : spanIn O {v * y} = spanIn O {y} := by
  apply Set.Subset.antisymm
  · apply spanIn_le; rintro _ rfl; exact mul_mem_spanIn hv.1 (subset_spanIn _ _ rfl)
  · apply spanIn_le; intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    have e : v⁻¹ * (v * y) = y := by field_simp [hv.2.1]
    have h := mul_mem_spanIn hv.2.2 (subset_spanIn O {v * y} (Set.mem_singleton _))
    rwa [e] at h

theorem isUnitIn_of_spanIn_eq_spanIn_mul {O : Subalgebra k K} {v y : K} (hy : y ≠ 0) (hv : v ≠ 0)
    (h : spanIn O {y} = spanIn O {v * y}) : IsUnitIn O v := by
  have h1 : y ∈ spanIn O {v * y} := by rw [← h]; exact subset_spanIn _ _ rfl
  have h2 : v * y ∈ spanIn O {y} := by rw [h]; exact subset_spanIn _ _ rfl
  obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton.1 h1
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton.1 h2
  have e1 : v = s := mul_right_cancel₀ hy hs'
  have e2 : v⁻¹ = r := by
    have : y * 1 = y * (r * v) := by rw [mul_one]; nth_rewrite 1 [hr']; ring
    have := mul_left_cancel₀ hy this
    field_simp; linear_combination this
  exact ⟨e1 ▸ hs, hv, e2 ▸ hr⟩

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem mem_wallValuationRings_iff (hB : SubalgebraSpecProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hc : IsCubeOneVariable A B i μ N) {D R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ spec D) {f g : A.K} (hf : f ≠ 0) (hg : g ≠ 0)
    (ha : pullback A.space a R₀ = spanIn R₀ {f}) (hb : pullback A.space b R₀ = spanIn R₀ {g}) (O : Subalgebra k B.K) :
    O ∈ DescentIdeals.wallValuationRings A B i μ M a b R₀ ↔ IsValuationSubalgebra O ∧ adjoinInvUnitImages i D R₀ (normalizedAdjoinUnitAndElem i D (μ ^ M * i (g / f)) μ) ≤ O := by
  set w := μ ^ M * i (g / f) with hw
  have hμ0 : μ ≠ 0 := ne_zero_of_isCubeOneVariable hc
  have hif : i f ≠ 0 := (map_ne_zero i).2 hf
  have hig : i g ≠ 0 := (map_ne_zero i).2 hg
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ0) ((map_ne_zero i).2 (div_ne_zero hg hf))
  have hwf : μ ^ M * i g = w * i f := by rw [hw, map_div₀]; field_simp
  have hDR : D ≤ R₀ := ((hB.spec_iff.mp hR₀).2).1
  have hφ : ∀ r, (fun y => μ ^ M * i y) (r * g) = i r * (fun y => μ ^ M * i y) g := fun r => by
    simp only [map_mul]; ring
  constructor
  · rintro ⟨hO, hRO, hμO, hsp⟩
    have hR : ∀ r ∈ R₀, i r ∈ O := fun r hr => hRO hr
    rw [ha, hb, spanIn_image_spanIn_singleton i i f hR (fun r => map_mul i r f), spanIn_image_spanIn_singleton i _ g hR hφ] at hsp
    rw [hwf] at hsp
    have hu := isUnitIn_of_spanIn_eq_spanIn_mul hif hw0 hsp
    refine ⟨hO, Algebra.adjoin_le ?_⟩
    rintro x (hx | ⟨t, ht, htu, rfl⟩)
    · exact normalizedAdjoinUnitAndElem_le_of_isValuationSubalgebra i D w μ hB hO (fun d hd => hR d (hDR hd)) hu.1 hu.2.2 hμO hx
    · rw [← map_inv₀]; exact hR _ htu.2.2
  · rintro ⟨hO, hle⟩
    have hR : ∀ r ∈ R₀, i r ∈ O := fun r hr => hle (map_mem_adjoinInvUnitImages hB i hR₀ (fun d hd => map_mem_normalizedAdjoinUnitAndElem i D w μ hd) hr)
    have hwO : IsUnitIn O w := ⟨hle (le_adjoinInvUnitImages _ _ _ _ (unit_mem_normalizedAdjoinUnitAndElem i D w μ)), hw0, hle (le_adjoinInvUnitImages _ _ _ _ (inv_unit_mem_normalizedAdjoinUnitAndElem i D w μ))⟩
    refine ⟨hO, fun r hr => hR r hr, hle (le_adjoinInvUnitImages _ _ _ _ (elem_mem_normalizedAdjoinUnitAndElem i D w μ)), ?_⟩
    rw [ha, hb, spanIn_image_spanIn_singleton i i f hR (fun r => map_mul i r f), spanIn_image_spanIn_singleton i _ g hR hφ]
    rw [hwf, spanIn_singleton_unit_mul hwO]

theorem exists_ne_zero_map_mem_integralClosureIdeal_pow (hIc : IntegralClosureProperties k) (hB : SubalgebraSpecProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {D : Subalgebra k K} {M : ℕ} {c : K} (hc0 : c ≠ 0)
    (hμ0 : μ ≠ 0) {S : Set K'} (hSSubset : S ⊆ normalizedAdjoinUnitAndElem i D (μ ^ M * i c) μ)
    (hEc : ∀ y, i y ∈ normalizedAdjoinUnitAndElem i D (μ ^ M * i c) μ → y ∈ D) {s0 : K'} (hs0 : s0 ∈ S) (hs00 : s0 ≠ 0)
    (hsh : IsHomogeneous G s0) : ∃ d, d ≠ 0 ∧ d ∈ D ∧ i d ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (normalizedAdjoinUnitAndElem i D (μ ^ M * i c) μ) (S ^ M) := by
  set E := normalizedAdjoinUnitAndElem i D (μ ^ M * i c) μ
  obtain ⟨e, y, hy⟩ := exists_hasWeight_of_isHomogeneous hG hsh
  have hy0 : y ≠ 0 := by rintro rfl; apply hs00; rw [hy]; simp
  have hic : i c ≠ 0 := (map_ne_zero i).2 hc0
  refine ⟨y ^ M * c ^ (-e), mul_ne_zero (pow_ne_zero _ hy0) (zpow_ne_zero _ hc0), ?_⟩
  have hval : i (y ^ M * c ^ (-e)) = (μ ^ M * i c) ^ (-e) * s0 ^ M := by
    rw [hy, map_mul, map_pow, map_zpow₀, mul_zpow, mul_pow]
    have h1 : ((μ ^ M) ^ (-e) : K') * (μ ^ e) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_natCast (μ ^ e), ← zpow_mul, ← zpow_mul, ← zpow_add₀ hμ0]
      ring_nf; simp
    rw [show ((μ ^ M) ^ (-e) * i c ^ (-e) * (i y ^ M * (μ ^ e) ^ M) : K') =
      i y ^ M * i c ^ (-e) * ((μ ^ M) ^ (-e) * (μ ^ e) ^ M) by ring, h1, mul_one]
  have hmem : i (y ^ M * c ^ (-e)) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal E (S ^ M) := by
    rw [hval]
    apply hIc.span.2.2.1
    exact mul_mem_spanIn (unit_zpow_mem_normalizedAdjoinUnitAndElem i D _ μ (-e)) (subset_spanIn _ _ (Set.pow_mem_pow hs0))
  refine ⟨hEc _ ?_, hmem⟩
  exact (hIc.sub (isNormal_normalizedAdjoinUnitAndElem i D _ μ hB) (pow_subset_of_subset hSSubset M) hmem).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end IntegralClosurePowers

section LocalizationAwaySpans

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_union_eq_of_subset {R : Subalgebra k K} {X Y : Set K} (hXY : X ⊆ Y) (hY : spanIn R Y = Y) :
    spanIn R (X ∪ Y) = Y := by
  rw [Set.union_eq_self_of_subset_left hXY, hY]

theorem setOf_mul_eq_mul (R : Subalgebra k K) (X Y : Set K) :
    {x | ∃ p ∈ X, ∃ q ∈ Y, x = p * q} = X * Y := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩

theorem exists_localizationAway_eq_spanIn_singleton (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {D0 : Subalgebra k K}
    (hD0 : GlobalPresentations.IsAffineChart D0) (hD0W : spec D0 ⊆ W) {R : Subalgebra k K} (hR : R ∈ spec D0) {x : K}
    (hx : J R = spanIn R {x}) (hx0 : x ≠ 0) :
    ∃ φ ∈ D0, IsUnitIn R φ ∧ ∃ t, t ≠ 0 ∧ ∀ R' ∈ spec (localizationAway D0 φ), J R' = spanIn R' {t} := by
  obtain ⟨S, hSf, hSD, -, hSg⟩ := hJ D0 hD0 hD0W
  have hRl : IsLocalSubalgebra R := (hB.spec_iff.mp hR).1
  have h1 : spanIn R S = spanIn R {x} := by rw [← hSg R hR, hx]
  obtain ⟨t, htS, ht0, hSt⟩ := hB.gen_of_princ hRl hx0 h1
  have hT : (fun s => s / t) '' S ⊆ R := by
    rintro _ ⟨s, hs, rfl⟩
    have : s ∈ spanIn R {t} := by rw [← hSt]; exact subset_spanIn _ _ hs
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 this
    field_simp
    exact hr
  obtain ⟨φ, hφ, hφu, hTφ⟩ := hB.spread hR (hSf.image _) hT
  refine ⟨φ, hφ, hφu, t, ht0, fun R' hR' => ?_⟩
  have hspec := (hB.away_chart hD0 hφ hφu.2.1).2
  have hR'0 : R' ∈ spec D0 := by rw [hspec] at hR'; exact hR'.1
  have hle : localizationAway D0 φ ≤ R' := ((hB.spec_iff.mp hR').2).1
  rw [hSg R' hR'0]
  apply Set.Subset.antisymm
  · apply spanIn_le
    intro s hs
    have e : s = s / t * t := by field_simp
    rw [e]
    exact mul_mem_spanIn (hle (hTφ ⟨s, hs, rfl⟩)) (subset_spanIn _ _ rfl)
  · apply spanIn_le
    rintro _ rfl
    exact subset_spanIn _ _ htS

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_pullback_eq_spanIn_of_mem_quotientOpen (hI : IdealSheafProperties k) (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) {A : LocalizedFrame k} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b)) {R : Subalgebra k A.K} (hR : R ∈ quotientOpen A N M a b) :
    (∃ f, f ≠ 0 ∧ pullback A.space a R = spanIn R {f}) ∧ (∃ g, g ≠ 0 ∧ pullback A.space b R = spanIn R {g}) := by
  obtain ⟨hRn, hab, hπ⟩ := hR
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨h, hh⟩ := (hN.var hXv hsI).2.2.1 R hRn
  obtain ⟨Rx, hRx, j, hj, hj0, affineChart, -, hsp, hdom⟩ := hRn
  have hRl : IsLocalSubalgebra R := (hB.spec_iff.mp hsp).1
  have hex : ∃ R0 ∈ A.space, Dominates R R0 := ⟨Rx, hRx, hdom⟩
  have h1 := (hI.pull_ops (I := addIdeal a b) (J := addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) hXv hRl hex).1
  have h2 := (hI.pull_ops (I := a) (J := b) hXv hRl hex).2.1
  have h3 := (hI.pull_ops (I := a) (J := mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) hXv hRl hex).2.1
  have h4 := (hI.pull_ops (I := powIdeal A.boundaryIdeal (N * M)) (J := b) hXv hRl hex).1
  have h5 := (hI.pull_ops (I := A.boundaryIdeal) (J := A.boundaryIdeal) hXv hRl hex).2.2 (N * M)
  have h6 : pullback A.space A.boundaryIdeal R = A.boundaryIdeal R :=
    hI.pull_pull (W := A.F.X) (W' := A.space) hXv hXv (fun R' hR' => ⟨R', hR', le_rfl, subset_rfl⟩) hRl hex
  have h7 : powIdeal (pullback A.space A.boundaryIdeal) (N * M) R = powIdeal A.boundaryIdeal (N * M) R := by unfold powIdeal; rw [h6]
  have hm : pullback A.space (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) R = mulIdeal (powIdeal A.boundaryIdeal (N * M)) (pullback A.space b) R := by
    rw [h4]; unfold mulIdeal; rw [h5, h7]
  have hP : pullback A.space (addIdeal a b) R = pullback A.space b R := by
    rw [h2]; exact spanIn_union_eq_of_subset hab spanIn_spanIn
  have hQ : pullback A.space (addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) R = pullback A.space a R := by
    rw [h3]
    show spanIn R (pullback A.space a R ∪ pullback A.space (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) R) = _
    rw [hm, Set.union_eq_self_of_subset_right hπ]
    exact spanIn_spanIn
  have hs : pullback A.space (quotientCenterIdeal A N M a b) R = spanIn R {x | ∃ p ∈ pullback A.space b R, ∃ q ∈ pullback A.space a R, x = p * q} := by
    unfold quotientCenterIdeal
    rw [h1]
    show spanIn R {f | ∃ a_1 ∈ pullback A.space (addIdeal a b) R, ∃ b_1 ∈ pullback A.space (addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) R,
      f = a_1 * b_1} = _
    rw [hP, hQ]
  have hh0 : h ≠ 0 := by
    rintro rfl
    have hjm : j ∈ pullback A.space (quotientCenterIdeal A N M a b) R := subset_spanIn _ _ ⟨Rx, hRx, hdom, hj⟩
    rw [hh] at hjm
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.1 hjm
    exact hj0 (by rw [hr, mul_zero])
  have hsub : Submodule.span R (pullback A.space b R) * Submodule.span R (pullback A.space a R) = Submodule.span R {h} := by
    rw [Submodule.span_mul_span]
    apply SetLike.coe_injective
    show spanIn R (pullback A.space b R * pullback A.space a R) = spanIn R {h}
    rw [← setOf_mul_eq_mul R, ← hs, hh]
  have hsub' : Submodule.span R (pullback A.space a R) * Submodule.span R (pullback A.space b R) = Submodule.span R {h} := by
    rw [mul_comm]; exact hsub
  obtain ⟨β, hβ0, hβ⟩ := hB.princ_factor hRl hh0 hsub
  obtain ⟨α, hα0, hα⟩ := hB.princ_factor hRl hh0 hsub'
  refine ⟨⟨α, hα0, ?_⟩, ⟨β, hβ0, ?_⟩⟩
  · show pullback A.space a R = ((Submodule.span R {α} : Submodule R A.K) : Set A.K)
    rw [← hα]
    exact spanIn_spanIn.symm
  · show pullback A.space b R = ((Submodule.span R {β} : Submodule R A.K) : Set A.K)
    rw [← hβ]
    exact spanIn_spanIn.symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end LocalizationAwaySpans

section PrincipalAffineCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_isAffineChart_principal_of_mem_quotientOpen (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {A : LocalizedFrame k} {N M : ℕ}
    {a b : IdealSheaf k A.K} (hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b)) (hUo : IsOpenIn (quotientOpen A N M a b) (normalizedBlowup A.space (quotientCenterIdeal A N M a b)))
    (ha : IsCoherentIdeal A.space a) (hb : IsCoherentIdeal A.space b) {R : Subalgebra k A.K} (hR : R ∈ quotientOpen A N M a b) :
    ∃ (D : Subalgebra k A.K) (f g : A.K), GlobalPresentations.IsAffineChart D ∧ R ∈ spec D ∧ spec D ⊆ quotientOpen A N M a b ∧ f ≠ 0 ∧
      g ≠ 0 ∧ (g / f)⁻¹ ∈ D ∧ ∀ R' ∈ spec D, pullback A.space a R' = spanIn R' {f} ∧ pullback A.space b R' = spanIn R' {g} := by
  set W := normalizedBlowup A.space (quotientCenterIdeal A N M a b)
  have hWv : IsNormalSeparatedVariety W := (hN.var A.F.var hsI).1
  have hWo : IsOpenIn W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  have hOver : LiesOver W A.space := fun R' hR' => by
    obtain ⟨Rx, hRx, _, _, _, _, _, _, hdom⟩ := hR'
    exact ⟨Rx, hRx, hdom⟩
  have hIa : IsCoherentIdeal W (pullback A.space a) := (hI.pull_idl A.F.var hWo hOver ha).1
  have hIb : IsCoherentIdeal W (pullback A.space b) := (hI.pull_idl A.F.var hWo hOver hb).1
  obtain ⟨D0, hD0, hRD0, hD0U⟩ := hUo.2 R hR
  obtain ⟨⟨f0, hf0, hfa⟩, ⟨g0, hg0, hgb⟩⟩ := exists_pullback_eq_spanIn_of_mem_quotientOpen hI hB hN hsI hR
  obtain ⟨φ, hφ, hφu, f, hf, hfD1⟩ := exists_localizationAway_eq_spanIn_singleton hB hIa hD0 (hD0U.trans hUo.1) hRD0 hfa hf0
  have hD1 := hB.away_chart hD0 hφ hφu.2.1
  have hD1s : spec (localizationAway D0 φ) ⊆ spec D0 := by
    rw [hD1.2]
    exact fun R' h => h.1
  have hRD1 : R ∈ spec (localizationAway D0 φ) := by
    rw [hD1.2]
    exact ⟨hRD0, hφu⟩
  obtain ⟨ψ, hψ, hψu, g, hg, hgD2⟩ :=
    exists_localizationAway_eq_spanIn_singleton hB hIb hD1.1 ((hD1s.trans hD0U).trans hUo.1) hRD1 hgb hg0
  have hD2 := hB.away_chart hD1.1 hψ hψu.2.1
  have hD2s : spec (localizationAway (localizationAway D0 φ) ψ) ⊆ spec (localizationAway D0 φ) := by
    rw [hD2.2]
    exact fun R' h => h.1
  have hRD2 : R ∈ spec (localizationAway (localizationAway D0 φ) ψ) := by
    rw [hD2.2]
    exact ⟨hRD1, hψu⟩
  have hU2 : spec (localizationAway (localizationAway D0 φ) ψ) ⊆ quotientOpen A N M a b := (hD2s.trans hD1s).trans hD0U
  refine ⟨localizationAway (localizationAway D0 φ) ψ, f, g, hD2.1, hRD2, hU2, hf, hg, ?_,
    fun R' hR' => ⟨hfD1 R' (hD2s hR'), hgD2 R' hR'⟩⟩
  rw [hB.mem_local]
  intro R' hR'
  have hab := (hU2 hR').2.1
  rw [hfD1 R' (hD2s hR'), hgD2 R' hR'] at hab
  obtain ⟨r, hr, hrf⟩ := mem_spanIn_singleton.1 (hab (subset_spanIn _ _ rfl))
  have hgr : (g / f)⁻¹ = r := by
    rw [inv_div, hrf]
    field_simp
  rw [hgr]
  exact hr

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

end PrincipalAffineCharts

section DescentIdealCoherence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open scoped Pointwise
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem descentIdealIsCoherent (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hGr : GradedSubalgebraProperties k)
    (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hMG : WeightGradingExists k) (hGL : InvariantChartDescends k) (hQU : QuotientOpenLiesOver k) : DescentIdeals.DescentIdealIsCoherent k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨hs, hUo, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b) := hs.1.1
  obtain ⟨G, hG, hG2⟩ := hMG A B i μ N hc
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen; rwa [Set.range_const] at this
  have htr : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hμ0 : μ ≠ 0 := ne_zero_of_isCubeOneVariable hc
  apply hI.loc
  intro R hR
  obtain ⟨D, f, g, hD, hRD, hDU, hf, hg, hcD, hDab⟩ := exists_isAffineChart_principal_of_mem_quotientOpen hB hV hI hN hsI hUo ha.1.1 hb.1.1 hR
  have hc0 : g / f ≠ 0 := div_ne_zero hg hf
  set c := g / f with hcdef
  set w := μ ^ M * i c with hwdef
  have hic : i c ≠ 0 := (map_ne_zero i).2 hc0
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ0) hic
  have hE : GlobalPresentations.IsAffineChart (normalizedAdjoinUnitAndElem i D w μ) := isAffineChart_normalizedAdjoinUnitAndElem i D w μ hNF hD hgen
  have hwt : HasWeight i μ (M : ℤ) w := ⟨c, by rw [zpow_natCast, mul_comm]⟩
  have hwt' : HasWeight i μ (-(M : ℤ)) w⁻¹ := ⟨c⁻¹, by rw [hwdef, mul_inv, map_inv₀, zpow_neg, zpow_natCast, mul_comm]⟩
  have hEi : G.IsGradedSubalgebra (normalizedAdjoinUnitAndElem i D w μ) := isInvariant_weight_normalizedAdjoin i D w μ hG hGr hNI hD hgen hwt hwt'
  have hwU : IsUnitIn (normalizedAdjoinUnitAndElem i D w μ) w := ⟨unit_mem_normalizedAdjoinUnitAndElem i D w μ, hw0, inv_unit_mem_normalizedAdjoinUnitAndElem i D w μ⟩
  obtain ⟨-, -, -, h4⟩ := hGL A.K B.K i μ (normalizedAdjoinUnitAndElem i D w μ) M c htr hgen hM hE (isWeightInvariant_of_isGradedSubalgebra hG hEi) hwU
  have hEc : ∀ y, i y ∈ normalizedAdjoinUnitAndElem i D w μ → y ∈ D := fun y hy =>
    mem_of_map_mem_normalizedAdjoinUnitAndElem i D w μ hB hD hM hc0 hcD rfl (h4 D) hy
  have hover := exists_dominates_of_mem_spec_normalizedAdjoinUnitAndElem hB hc hM hf hg hDU (fun R' h => (hDab R' h).1) (fun R' h => (hDab R' h).2) hE
  obtain ⟨S, -, hSg, hSh, hS0, hSne⟩ := exists_finite_homogeneous_isGeneratedOn_pullback hI hG hG2 hΞ hE hEi hover
  obtain ⟨s0, hs0⟩ := hSne
  obtain ⟨d, hd0, hdD, hdI⟩ := exists_ne_zero_map_mem_integralClosureIdeal_pow hIc hB hG hc0 hμ0 hSg.1 hEc hs0 (hS0 s0 hs0) (hSh s0 hs0)
  set J : Set A.K := {d | d ∈ D ∧ i d ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (normalizedAdjoinUnitAndElem i D w μ) (S ^ M)} with hJdef
  have hIcl : spanIn (normalizedAdjoinUnitAndElem i D w μ) (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (normalizedAdjoinUnitAndElem i D w μ) (S ^ M)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (normalizedAdjoinUnitAndElem i D w μ) (S ^ M) := hIc.span.1
  have hJspan : spanIn D J = J := by
    apply Set.Subset.antisymm
    · intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hy
      | zero => exact ⟨zero_mem _, by rw [map_zero, ← hIcl]; exact zero_mem_spanIn⟩
      | add y z _ _ hy hz =>
        refine ⟨add_mem hy.1 hz.1, ?_⟩
        rw [map_add, ← hIcl]
        exact add_mem_spanIn (by rw [hIcl]; exact hy.2) (by rw [hIcl]; exact hz.2)
      | smul r y _ hy =>
        rw [Subalgebra.smul_def, smul_eq_mul]
        refine ⟨mul_mem r.2 hy.1, ?_⟩
        rw [map_mul, ← hIcl]
        exact mul_mem_spanIn (map_mem_normalizedAdjoinUnitAndElem i D w μ r.2) (by rw [hIcl]; exact hy.2)
    · exact subset_spanIn _ _
  have hJD : J ⊆ D := fun x hx => hx.1
  obtain ⟨T, hTJ, hTf, hTspan⟩ := hB.fin_span (hB.chart hD).1 hJD
  have hT : spanIn D T = J := hTspan.trans hJspan
  have hTne : ∃ t ∈ T, t ≠ 0 := by
    by_contra hne
    push_neg at hne
    have hdT : d ∈ spanIn D T := by rw [hT]; exact ⟨hdD, hdI⟩
    have hT0 : spanIn D T ⊆ spanIn D {0} := spanIn_mono (fun t ht => hne t ht)
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.1 (hT0 hdT)
    exact hd0 (by rw [hr, mul_zero])
  refine ⟨D, T, hD, hRD, ⟨hTJ.trans hJD, fun R' hR' => ?_⟩, hTne⟩
  exact setOf_forall_mem_valuation_eq_spanIn hB hIc i (powIdeal (pullback B.space Ξ) M) (DescentIdeals.wallValuationRings A B i μ M a b R') T hR'
    (fun d hd => map_mem_normalizedAdjoinUnitAndElem i D w μ hd) hEc (isNormal_normalizedAdjoinUnitAndElem i D w μ hB) (pow_subset_of_subset hSg.1 M)
    (fun O => mem_wallValuationRings_iff hB hc hR' hf hg (hDab R' hR').1 (hDab R' hR').2 O)
    (fun O hO hEO => powIdeal_pullback_eq_spanIn_pow_of_isValuationSubalgebra hB hI hover hSg M hO hEO) hT

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end DescentIdealCoherence
