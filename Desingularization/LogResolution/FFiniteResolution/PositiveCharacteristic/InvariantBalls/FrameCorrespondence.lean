module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions

@[expose] public section

section MapSubalgebra

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def mapSubalgebra (κ : K ≃ₐ[k] K') (R : Subalgebra k K) : Subalgebra k K' := R.map (κ : K →ₐ[k] K')

variable (κ : K ≃ₐ[k] K')

theorem mem_mapSubalgebra {R : Subalgebra k K} {y : K'} : y ∈ mapSubalgebra κ R ↔ κ.symm y ∈ R := by
  unfold mapSubalgebra; rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by simp⟩

theorem mapSubalgebra_symm_mapSubalgebra (R : Subalgebra k K) : mapSubalgebra κ.symm (mapSubalgebra κ R) = R := by
  ext x; rw [mem_mapSubalgebra, mem_mapSubalgebra]; simp

theorem mapSubalgebra_mapSubalgebra_symm (R : Subalgebra k K') : mapSubalgebra κ (mapSubalgebra κ.symm R) = R := by
  ext x; rw [mem_mapSubalgebra, mem_mapSubalgebra]; simp

theorem mapSubalgebra_le_mapSubalgebra_iff {R R' : Subalgebra k K} : mapSubalgebra κ R ≤ mapSubalgebra κ R' ↔ R ≤ R' := by
  constructor
  · intro h x hx
    have := h (show κ x ∈ mapSubalgebra κ R from (mem_mapSubalgebra κ).2 (by simpa using hx))
    rw [mem_mapSubalgebra] at this; simpa using this
  · intro h y hy; rw [mem_mapSubalgebra] at hy ⊢; exact h hy

theorem mem_image_iff_symm_mem {S : Set K} {y : K'} : y ∈ (κ : K → K') '' S ↔ κ.symm y ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by simp⟩

theorem symm_image_image (S : Set K) : (κ.symm : K' → K) '' ((κ : K → K') '' S) = S := by
  ext x; rw [mem_image_iff_symm_mem, mem_image_iff_symm_mem]; simp

theorem isUnitIn_mapSubalgebra_iff {R : Subalgebra k K} {y : K'} : IsUnitIn (mapSubalgebra κ R) y ↔ IsUnitIn R (κ.symm y) := by
  unfold IsUnitIn; rw [mem_mapSubalgebra, mem_mapSubalgebra, map_inv₀]
  simp only [ne_eq, map_eq_zero_iff _ κ.symm.injective]

theorem mem_nonUnitsIn_mapSubalgebra {R : Subalgebra k K} {y : K'} : y ∈ nonUnitsIn (mapSubalgebra κ R) ↔ κ.symm y ∈ nonUnitsIn R := by
  unfold nonUnitsIn; simp only [Set.mem_setOf_eq, mem_mapSubalgebra, isUnitIn_mapSubalgebra_iff]

theorem map_mem_spanIn_map (φ : K →ₐ[k] K') {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ spanIn R S) :
    φ x ∈ spanIn (R.map φ) (φ '' S) := by
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : φ (r • x) = (⟨φ r, Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩⟩ : R.map φ) • φ x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem mem_spanIn_mapSubalgebra_image {R : Subalgebra k K} {S : Set K} {y : K'} :
    y ∈ spanIn (mapSubalgebra κ R) ((κ : K → K') '' S) ↔ κ.symm y ∈ spanIn R S := by
  constructor
  · intro h
    have := map_mem_spanIn_map (κ.symm : K' →ₐ[k] K) h
    have e1 : (mapSubalgebra κ R).map (κ.symm : K' →ₐ[k] K) = R := mapSubalgebra_symm_mapSubalgebra κ R
    have e2 : (κ.symm : K' →ₐ[k] K) '' ((κ : K → K') '' S) = S := symm_image_image κ S
    rw [e1, e2] at this; exact this
  · intro h
    have := map_mem_spanIn_map (κ : K →ₐ[k] K') h
    simp only [AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply] at this
    exact this

theorem mem_radicalIn_mapSubalgebra_image {R : Subalgebra k K} {S : Set K} {y : K'} :
    y ∈ radicalIn (mapSubalgebra κ R) ((κ : K → K') '' S) ↔ κ.symm y ∈ radicalIn R S := by
  unfold radicalIn; simp only [Set.mem_setOf_eq, mem_mapSubalgebra, mem_spanIn_mapSubalgebra_image, map_pow]

theorem dominates_mapSubalgebra_iff {R R' : Subalgebra k K} : Dominates (mapSubalgebra κ R') (mapSubalgebra κ R) ↔ Dominates R' R := by
  unfold Dominates; rw [mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · have := h (show κ x ∈ nonUnitsIn (mapSubalgebra κ R) from (mem_nonUnitsIn_mapSubalgebra κ).2 (by simpa using hx))
    rw [mem_nonUnitsIn_mapSubalgebra] at this; simpa using this
  · rw [mem_nonUnitsIn_mapSubalgebra] at hy ⊢; exact h hy

theorem isValuationSubalgebra_mapSubalgebra_iff {O : Subalgebra k K} : BirationalSubalgebras.IsValuationSubalgebra (mapSubalgebra κ O) ↔ BirationalSubalgebras.IsValuationSubalgebra O := by
  unfold BirationalSubalgebras.IsValuationSubalgebra
  constructor
  · intro h x; have := h (κ x); rw [mem_mapSubalgebra, mem_mapSubalgebra, map_inv₀] at this; simpa using this
  · intro h y; rw [mem_mapSubalgebra, mem_mapSubalgebra, map_inv₀]; exact h _

theorem isLocalSubalgebra_mapSubalgebra_iff {R : Subalgebra k K} : BirationalSubalgebras.IsLocalSubalgebra (mapSubalgebra κ R) ↔ BirationalSubalgebras.IsLocalSubalgebra R := by
  unfold BirationalSubalgebras.IsLocalSubalgebra
  constructor
  · intro h x hx
    have := h (κ x) ((mem_mapSubalgebra κ).2 (by simpa using hx))
    rw [isUnitIn_mapSubalgebra_iff, isUnitIn_mapSubalgebra_iff, map_sub, map_one] at this; simpa using this
  · intro h y hy; rw [mem_mapSubalgebra] at hy; rw [isUnitIn_mapSubalgebra_iff, isUnitIn_mapSubalgebra_iff, map_sub, map_one]; exact h _ hy

theorem isLocalizationOf_mapSubalgebra_iff {A R : Subalgebra k K} : BirationalSubalgebras.IsLocalizationOf (mapSubalgebra κ A) (mapSubalgebra κ R) ↔ BirationalSubalgebras.IsLocalizationOf A R := by
  unfold BirationalSubalgebras.IsLocalizationOf; rw [mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · obtain ⟨a, ha, b, hb, hu, he⟩ := h (κ x) ((mem_mapSubalgebra κ).2 (by simpa using hx))
    rw [mem_mapSubalgebra] at ha hb; rw [isUnitIn_mapSubalgebra_iff] at hu
    refine ⟨_, ha, _, hb, hu, ?_⟩
    have := congrArg κ.symm he; simpa [map_div₀] using this
  · rw [mem_mapSubalgebra] at hy
    obtain ⟨a, ha, b, hb, hu, he⟩ := h _ hy
    refine ⟨κ a, (mem_mapSubalgebra κ).2 (by simpa using ha), κ b, (mem_mapSubalgebra κ).2 (by simpa using hb),
      (isUnitIn_mapSubalgebra_iff κ).2 (by simpa using hu), ?_⟩
    have := congrArg κ he; simpa [map_div₀] using this

theorem mapSubalgebra_mem_spec_iff (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} : mapSubalgebra κ R ∈ spec (mapSubalgebra κ A) ↔ R ∈ spec A := by
  rw [hB.spec_iff, hB.spec_iff, isLocalSubalgebra_mapSubalgebra_iff, isLocalizationOf_mapSubalgebra_iff]

theorem mapSubalgebra_adjoin (S : Set K) : mapSubalgebra κ (Algebra.adjoin k S) = Algebra.adjoin k ((κ : K → K') '' S) := by
  unfold mapSubalgebra; rw [AlgHom.map_adjoin]; rfl

theorem isIntegral_mapSubalgebra_iff (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {y : K'} :
    IsIntegral (mapSubalgebra κ A) y ↔ IsIntegral A (κ.symm y) := by
  rw [hB.normal_val, hB.normal_val]
  constructor
  · intro h O hO hAO
    have := h (mapSubalgebra κ O) ((isValuationSubalgebra_mapSubalgebra_iff κ).2 hO) ((mapSubalgebra_le_mapSubalgebra_iff κ).2 hAO)
    rwa [mem_mapSubalgebra] at this
  · intro h O' hO' hAO'
    have h1 := h (mapSubalgebra κ.symm O') ((isValuationSubalgebra_mapSubalgebra_iff κ.symm).2 hO')
      (by rw [← mapSubalgebra_symm_mapSubalgebra κ A]; exact (mapSubalgebra_le_mapSubalgebra_iff κ.symm).2 hAO')
    rw [mem_mapSubalgebra] at h1; simpa using h1

theorem mapSubalgebra_normalization (hB : SubalgebraSpecProperties k) (A : Subalgebra k K) :
    mapSubalgebra κ (GlobalPresentations.normalization A) = GlobalPresentations.normalization (mapSubalgebra κ A) := by
  unfold GlobalPresentations.normalization; rw [mapSubalgebra_adjoin]; congr 1
  ext y; rw [mem_image_iff_symm_mem]; simp only [Set.mem_setOf_eq, isIntegral_mapSubalgebra_iff κ hB]

theorem isAffineChart_mapSubalgebra (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} (h : GlobalPresentations.IsAffineChart A) :
    GlobalPresentations.IsAffineChart (mapSubalgebra κ A) := by
  obtain ⟨hfg, hfr, hic⟩ := h
  refine ⟨hfg.map _, fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, he⟩ := hfr (κ.symm y)
    refine ⟨κ a, (mem_mapSubalgebra κ).2 (by simpa using ha), κ b, (mem_mapSubalgebra κ).2 (by simpa using hb),
      by simpa using hb0, ?_⟩
    have := congrArg κ he; simpa [map_div₀] using this
  · rw [isIntegral_mapSubalgebra_iff κ hB] at hy; rw [mem_mapSubalgebra]; exact hic _ hy

theorem isAffineChart_mapSubalgebra_iff (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} : GlobalPresentations.IsAffineChart (mapSubalgebra κ A) ↔ GlobalPresentations.IsAffineChart A := by
  refine ⟨fun h => ?_, isAffineChart_mapSubalgebra κ hB⟩
  have := isAffineChart_mapSubalgebra κ.symm hB h; rwa [mapSubalgebra_symm_mapSubalgebra] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end MapSubalgebra

section MapIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def mapSpace (κ : K ≃ₐ[k] K') (W : BirationalSpace k K) : BirationalSpace k K' := {R' | mapSubalgebra κ.symm R' ∈ W}

def mapIdeal (κ : K ≃ₐ[k] K') (J : IdealSheaf k K) : IdealSheaf k K' := fun R' => (κ : K → K') '' J (mapSubalgebra κ.symm R')

variable (κ : K ≃ₐ[k] K')

theorem mapSubalgebra_mem_mapSpace_iff {W : BirationalSpace k K} {R : Subalgebra k K} : mapSubalgebra κ R ∈ mapSpace κ W ↔ R ∈ W := by
  unfold mapSpace; rw [Set.mem_setOf_eq, mapSubalgebra_symm_mapSubalgebra]

theorem mapIdeal_mapSubalgebra (J : IdealSheaf k K) (R : Subalgebra k K) : mapIdeal κ J (mapSubalgebra κ R) = (κ : K → K') '' J R := by
  unfold mapIdeal; rw [mapSubalgebra_symm_mapSubalgebra]

theorem mapSpace_symm_mapSpace (W : BirationalSpace k K) : mapSpace κ.symm (mapSpace κ W) = W := by
  ext R; unfold mapSpace; simp only [Set.mem_setOf_eq, AlgEquiv.symm_symm, mapSubalgebra_symm_mapSubalgebra]

theorem mapIdeal_symm_mapIdeal (J : IdealSheaf k K) : mapIdeal κ.symm (mapIdeal κ J) = J := by
  funext R; unfold mapIdeal; simp only [AlgEquiv.symm_symm, mapSubalgebra_symm_mapSubalgebra]; exact symm_image_image κ _

theorem mem_mapIdeal {J : IdealSheaf k K} {R' : Subalgebra k K'} {y : K'} : y ∈ mapIdeal κ J R' ↔ κ.symm y ∈ J (mapSubalgebra κ.symm R') := by
  unfold mapIdeal; exact mem_image_iff_symm_mem κ

theorem coe_mapSubalgebra (R : Subalgebra k K) : ((mapSubalgebra κ R : Subalgebra k K') : Set K') = (κ : K → K') '' (R : Set K) := by
  unfold mapSubalgebra; rw [Subalgebra.coe_map]; rfl

theorem mapSubalgebra_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) :
    mapSubalgebra κ R' ∈ normalizedBlowup (mapSpace κ W) (mapIdeal κ J) := by
  obtain ⟨R, hR, j, hj, hj0, A, rfl, hsp, hdom⟩ := h
  refine ⟨mapSubalgebra κ R, (mapSubalgebra_mem_mapSpace_iff κ).2 hR, κ j, by rw [mapIdeal_mapSubalgebra]; exact ⟨j, hj, rfl⟩, by simpa using hj0, _, rfl, ?_,
    (dominates_mapSubalgebra_iff κ).2 hdom⟩
  rw [← mapSubalgebra_mem_spec_iff κ hB] at hsp
  convert hsp using 2
  rw [mapSubalgebra_normalization κ hB, mapSubalgebra_adjoin, Set.image_union, Set.image_image, ← coe_mapSubalgebra, mapIdeal_mapSubalgebra, Set.image_image]
  congr 3
  funext f; simp [map_div₀]

theorem image_spanIn (R : Subalgebra k K) (S : Set K) :
    (κ : K → K') '' spanIn R S = spanIn (mapSubalgebra κ R) ((κ : K → K') '' S) := by
  ext y; rw [mem_image_iff_symm_mem, mem_spanIn_mapSubalgebra_image]

theorem isCoherentIdeal_mapSpace (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal W J) : IsCoherentIdeal (mapSpace κ W) (mapIdeal κ J) := by
  intro A' hA' hsub
  have hA : GlobalPresentations.IsAffineChart (mapSubalgebra κ.symm A') := (isAffineChart_mapSubalgebra_iff κ.symm hB).2 hA'
  have hsub' : spec (mapSubalgebra κ.symm A') ⊆ W := by
    intro R hR
    have : mapSubalgebra κ R ∈ spec A' := by
      rw [← mapSubalgebra_mapSubalgebra_symm κ A']; exact (mapSubalgebra_mem_spec_iff κ hB).2 (by simpa using hR)
    have := hsub this; rwa [mapSubalgebra_mem_mapSpace_iff] at this
  obtain ⟨S, hSf, hSA, ⟨f, hfS, hf0⟩, hJS⟩ := h _ hA hsub'
  refine ⟨(κ : K → K') '' S, hSf.image _, fun y hy => ?_, ⟨κ f, ⟨f, hfS, rfl⟩, by simpa using hf0⟩, fun R' hR' => ?_⟩
  · rw [mem_image_iff_symm_mem] at hy; have := hSA hy; rw [SetLike.mem_coe, mem_mapSubalgebra] at this; simpa using this
  · have hR : mapSubalgebra κ.symm R' ∈ spec (mapSubalgebra κ.symm A') := (mapSubalgebra_mem_spec_iff κ.symm hB).2 hR'
    unfold mapIdeal; rw [hJS _ hR, image_spanIn, mapSubalgebra_mapSubalgebra_symm]

theorem mapIdeal_pullback (W : BirationalSpace k K) (J : IdealSheaf k K) : mapIdeal κ (pullback W J) = pullback (mapSpace κ W) (mapIdeal κ J) := by
  funext R'
  unfold pullback
  rw [mapIdeal, image_spanIn, mapSubalgebra_mapSubalgebra_symm]
  congr 1
  ext y
  simp only [mem_image_iff_symm_mem, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    refine ⟨mapSubalgebra κ R, (mapSubalgebra_mem_mapSpace_iff κ).2 hR, ?_, by rw [mapIdeal_mapSubalgebra]; exact (mem_image_iff_symm_mem κ).2 hf⟩
    rw [← mapSubalgebra_mapSubalgebra_symm κ R', dominates_mapSubalgebra_iff]; exact hd
  · rintro ⟨R₁, hR₁, hd, hf⟩
    refine ⟨mapSubalgebra κ.symm R₁, hR₁, ?_, ?_⟩
    · rw [← dominates_mapSubalgebra_iff κ, mapSubalgebra_mapSubalgebra_symm, mapSubalgebra_mapSubalgebra_symm]; exact hd
    · rw [mem_mapIdeal] at hf; exact hf

theorem isCosupportedIn_mapSpace {W : BirationalSpace k K} {J π : IdealSheaf k K} (h : IsCosupportedIn W J π) : IsCosupportedIn (mapSpace κ W) (mapIdeal κ J) (mapIdeal κ π) := by
  intro R' hR' y hy
  rw [mem_mapIdeal] at hy
  have := h _ hR' hy
  rw [← mem_radicalIn_mapSubalgebra_image κ, mapSubalgebra_mapSubalgebra_symm] at this
  simpa [mapIdeal] using this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end MapIdeal

section FrameCorrespondence

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

structure FramesCorrespond {j j' : ℕ} (F : TorusVarietyWithBoundary k K j) (F' : TorusVarietyWithBoundary k K' j') (κ : K ≃ₐ[k] K') : Prop where
  X : F'.X = mapSpace κ F.X
  π : ∀ R ∈ F.X, F'.π (mapSubalgebra κ R) = (κ : K → K') '' F.π R
  hom : ∀ x, BirationalSubalgebras.IsHomogeneous F.G x ↔ BirationalSubalgebras.IsHomogeneous F'.G (κ x)

variable (κ : K ≃ₐ[k] K')

theorem FramesCorrespond.symm {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'} (h : FramesCorrespond F F' κ) : FramesCorrespond F' F κ.symm := by
  refine ⟨?_, fun R' hR' => ?_, fun y => ?_⟩
  · rw [h.X, mapSpace_symm_mapSpace]
  · have hR : mapSubalgebra κ.symm R' ∈ F.X := by rw [h.X] at hR'; exact hR'
    have := h.π _ hR
    rw [mapSubalgebra_mapSubalgebra_symm] at this
    rw [this, symm_image_image]
  · rw [h.hom (κ.symm y)]; simp

theorem pullback_congr {W : BirationalSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) : pullback W J = pullback W J' := by
  funext S; unfold pullback; congr 1; ext f
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [← h R hR]; exact hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [h R hR]; exact hf⟩

theorem FramesCorrespond.pullback_boundaryIdeal {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'} (h : FramesCorrespond F F' κ) :
    pullback F'.X F'.π = mapIdeal κ (pullback F.X F.π) := by
  rw [mapIdeal_pullback, h.X]
  apply pullback_congr
  intro R' hR'
  rw [← mapSubalgebra_mapSubalgebra_symm κ R', h.π _ hR', mapIdeal_mapSubalgebra]

theorem torusInvariant_mapSubalgebra_of_isHomogeneous (hGr : GradedSubalgebraProperties k) {j j' : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' j'}
    (hom : ∀ x, BirationalSubalgebras.IsHomogeneous G x → BirationalSubalgebras.IsHomogeneous G' (κ x)) {A : Subalgebra k K} (hA : G.IsGradedSubalgebra A) : G'.IsGradedSubalgebra (mapSubalgebra κ A) := by
  classical
  intro y hy
  have hy' : κ.symm y ∈ A := (mem_mapSubalgebra κ).1 hy
  obtain ⟨s, c, hc, he⟩ := hGr.decomp hA hy'
  have hy2 : y = ∑ l ∈ s, κ (c l) := by
    rw [← map_sum, ← he]; simp
  rw [hy2]
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨l', hl'⟩ := hom (c l) ⟨l, (hc l).1⟩
  refine Submodule.mem_iSup_of_mem l' ⟨hl', ?_⟩
  show κ (c l) ∈ mapSubalgebra κ A
  rw [mem_mapSubalgebra]; simpa using (hc l).2

theorem isHomogeneousIdeal_mapSpace (hB : SubalgebraSpecProperties k) (hGr : GradedSubalgebraProperties k) {j j' : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' j'}
    (hom : ∀ x, BirationalSubalgebras.IsHomogeneous G x ↔ BirationalSubalgebras.IsHomogeneous G' (κ x)) {W : BirationalSpace k K} {J : IdealSheaf k K} (h : G.IsHomogeneousIdeal W J) :
    G'.IsHomogeneousIdeal (mapSpace κ W) (mapIdeal κ J) := by
  intro A' hA' hinv hsub
  have hA : GlobalPresentations.IsAffineChart (mapSubalgebra κ.symm A') := (isAffineChart_mapSubalgebra_iff κ.symm hB).2 hA'
  have hinvA : G.IsGradedSubalgebra (mapSubalgebra κ.symm A') := torusInvariant_mapSubalgebra_of_isHomogeneous κ.symm hGr (fun y hy => by rw [hom]; simpa using hy) hinv
  have hsub' : spec (mapSubalgebra κ.symm A') ⊆ W := by
    intro R hR
    have : mapSubalgebra κ R ∈ spec A' := by
      rw [← mapSubalgebra_mapSubalgebra_symm κ A']; exact (mapSubalgebra_mem_spec_iff κ hB).2 (by simpa using hR)
    have := hsub this; rwa [mapSubalgebra_mem_mapSpace_iff] at this
  obtain ⟨S, hSA, hShom, hJS⟩ := h _ hA hinvA hsub'
  refine ⟨(κ : K → K') '' S, fun y hy => ?_, fun y hy => ?_, fun R' hR' => ?_⟩
  · rw [mem_image_iff_symm_mem] at hy; have := hSA hy; rw [SetLike.mem_coe, mem_mapSubalgebra] at this; simpa using this
  · rw [mem_image_iff_symm_mem] at hy; have := (hom _).1 (hShom _ hy); simp only [AlgEquiv.apply_symm_apply] at this; exact this
  · have hR : mapSubalgebra κ.symm R' ∈ spec (mapSubalgebra κ.symm A') := (mapSubalgebra_mem_spec_iff κ.symm hB).2 hR'
    unfold mapIdeal; rw [hJS _ hR, image_spanIn, mapSubalgebra_mapSubalgebra_symm]

theorem isAdmissibleIdeal_mapIdeal (hB : SubalgebraSpecProperties k) (hGr : GradedSubalgebraProperties k) {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'}
    (hF : FramesCorrespond F F' κ) {J : IdealSheaf k K} (h : F.IsAdmissibleIdeal F.X J) : F'.IsAdmissibleIdeal F'.X (mapIdeal κ J) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hF.X]; exact isCoherentIdeal_mapSpace κ hB h1
  · rw [hF.X]; exact isHomogeneousIdeal_mapSpace κ hB hGr hF.hom h2
  · rw [hF.pullback_boundaryIdeal, hF.X]; exact isCosupportedIn_mapSpace κ h3

section
variable {ζ : SeminormPoint k K} {ζ' : SeminormPoint k K'}

theorem support_eq_mapSubalgebra_of_isRestriction (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) : ζ'.R = mapSubalgebra κ ζ.R := by
  ext y; rw [mem_mapSubalgebra, h.1, Subalgebra.mem_comap]; simp

theorem toFun_apply_eq_of_isRestriction (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) (y : K') : ζ'.v y = ζ.v (κ.symm y) := by
  rw [h.2]; simp

theorem hasCenter_mapSubalgebra_iff (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {R : Subalgebra k K} :
    ζ'.HasCenterOn (mapSubalgebra κ R) ↔ ζ.HasCenterOn R := by
  unfold SeminormPoint.HasCenterOn
  rw [support_eq_mapSubalgebra_of_isRestriction κ h, mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr_right fun _ => ⟨fun H f hf => ?_, fun H y hy => ?_⟩
  · have := H (κ f) ((mem_mapSubalgebra κ).2 (by simpa using hf))
    rw [toFun_apply_eq_of_isRestriction κ h, isUnitIn_mapSubalgebra_iff] at this; simpa using this
  · rw [mem_mapSubalgebra] at hy; rw [toFun_apply_eq_of_isRestriction κ h, isUnitIn_mapSubalgebra_iff]; exact H _ hy

theorem idealNorm_mapSpace (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) (W : BirationalSpace k K) (J : IdealSheaf k K) :
    idealNorm (mapSpace κ W) (mapIdeal κ J) ζ' = idealNorm W J ζ := by
  unfold idealNorm; congr 1; ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨R', hR', hc, f, hf, rfl⟩
    rw [← mapSubalgebra_mapSubalgebra_symm κ R'] at hc hf
    rw [hasCenter_mapSubalgebra_iff κ h] at hc; rw [mapIdeal_mapSubalgebra, mem_image_iff_symm_mem] at hf
    exact ⟨_, hR', hc, _, hf, toFun_apply_eq_of_isRestriction κ h f⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    refine ⟨mapSubalgebra κ R, (mapSubalgebra_mem_mapSpace_iff κ).2 hR, (hasCenter_mapSubalgebra_iff κ h).2 hc, κ f, by rw [mapIdeal_mapSubalgebra]; exact ⟨f, hf, rfl⟩, ?_⟩
    rw [toFun_apply_eq_of_isRestriction κ h]; simp

end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end FrameCorrespondence
