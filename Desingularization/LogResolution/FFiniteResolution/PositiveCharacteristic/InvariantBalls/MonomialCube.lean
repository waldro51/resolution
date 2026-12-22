module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.FiniteCenters

@[expose] public section

section FrameCorrespondence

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
  simp only [map_div₀]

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

end FrameCorrespondence

section MapIdealInvariants

section MapLogCoordinates

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem image_nonUnitsIn (R : Subalgebra k K) : (κ : K → K') '' nonUnitsIn R = nonUnitsIn (mapSubalgebra κ R) := by
  ext y; rw [mem_image_iff_symm_mem, mem_nonUnitsIn_mapSubalgebra]

theorem image_radicalIn (R : Subalgebra k K) (S : Set K) : (κ : K → K') '' radicalIn R S = radicalIn (mapSubalgebra κ R) ((κ : K → K') '' S) := by
  ext y; rw [mem_image_iff_symm_mem, mem_radicalIn_mapSubalgebra_image]

theorem isResiduePBasisLift_mapSubalgebra {R : Subalgebra k K} {d : ℕ} {W : Fin d → K} (h : IsResiduePBasisLift R W) :
    IsResiduePBasisLift (mapSubalgebra κ R) (fun i => κ (W i)) := by
  have he : ringExpChar K' = ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K', Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]
  unfold IsResiduePBasisLift at h ⊢
  rw [he]
  obtain ⟨h1, h2, h3⟩ := h
  have hsum : ∀ c : (Fin d → Fin (ringExpChar K)) → K,
      κ (∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ ringExpChar K) =
        ∑ β, (∏ i, κ (W i) ^ (β i : ℕ)) * κ (c β) ^ ringExpChar K := fun c => by
    simp only [map_sum, map_mul, map_prod, map_pow]
  refine ⟨fun i => ?_, fun f hf => ?_, fun c hc hs β => ?_⟩
  · rw [mem_mapSubalgebra, AlgEquiv.symm_apply_apply]; exact h1 i
  · rw [mem_mapSubalgebra] at hf
    obtain ⟨c, hcR, hc⟩ := h2 _ hf
    refine ⟨fun β => κ (c β), fun β => by rw [mem_mapSubalgebra, AlgEquiv.symm_apply_apply]; exact hcR β, ?_⟩
    rw [← image_nonUnitsIn]
    refine ⟨_, hc, ?_⟩
    rw [map_sub, hsum, AlgEquiv.apply_symm_apply]
  · have hc' : ∀ β, κ.symm (c β) ∈ R := fun β => by have := hc β; rwa [mem_mapSubalgebra] at this
    have hs' : ∑ β, (∏ i, W i ^ (β i : ℕ)) * (κ.symm (c β)) ^ ringExpChar K ∈ nonUnitsIn R := by
      rw [← image_nonUnitsIn] at hs
      obtain ⟨x, hx, hxe⟩ := hs
      have : x = ∑ β, (∏ i, W i ^ (β i : ℕ)) * (κ.symm (c β)) ^ ringExpChar K := by
        apply κ.injective
        rw [hxe, hsum]; simp only [AlgEquiv.apply_symm_apply]
      rwa [← this]
    have := h3 _ hc' hs' β
    rw [← image_nonUnitsIn]; exact ⟨_, this, by simp⟩

theorem coe_prod_map_zpow {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    (((∏ i, (Units.map (κ : K →* K') (e i)) ^ a i : K'ˣ)) : K') = κ ((∏ i, e i ^ a i : Kˣ) : K) := by
  have hm : Units.map (κ : K →* K') (∏ i, e i ^ a i) = ∏ i, (Units.map (κ : K →* K') (e i)) ^ a i := by
    rw [map_prod]; simp only [map_zpow]
  rw [← hm]; rfl

noncomputable def mapLogCoord {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {πR' : Set K'}
    (hπ : πR' = (κ : K → K') '' πR) : LogCoordinates (mapSubalgebra κ R) πR' where
  r := C.r
  c := C.c
  d := C.d
  e := fun i => Units.map (κ : K →* K') (C.e i)
  Q := C.Q
  y := fun i => κ (C.y i)
  W := fun i => κ (C.W i)
  fg := C.fg
  sat := C.sat
  gen := C.gen
  maxl := by
    rw [← image_nonUnitsIn, C.maxl, image_spanIn]
    congr 1
    rw [Set.image_union, ← Set.range_comp]
    congr 1
    ext y; simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨a, ha, ha0, rfl⟩, rfl⟩; exact ⟨a, ha, ha0, (coe_prod_map_zpow κ C.e a).symm⟩
    · rintro ⟨a, ha, ha0, rfl⟩; exact ⟨_, ⟨a, ha, ha0, rfl⟩, (coe_prod_map_zpow κ C.e a).symm⟩
  res := isResiduePBasisLift_mapSubalgebra κ C.res
  dim := IsPDegree.of_ringEquiv κ.toRingEquiv C.dim
  bdry := by
    obtain ⟨a₀, ha₀, h1, h2⟩ := C.bdry
    refine ⟨a₀, ha₀, h1, ?_⟩
    rw [hπ, ← image_radicalIn, h2, image_radicalIn, Set.image_singleton, coe_prod_map_zpow]

noncomputable def mapTaylor {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' :=
  Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom ((MvPowerSeries.map (σ := σ) (κ : K →+* K')).comp
    ((τ : K →+* MvPowerSeries σ K).comp ((κ.symm : K' →ₐ[k] K) : K' →+* K)))

theorem mapTaylor_apply {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (f : K) :
    mapTaylor κ τ (κ f) = MvPowerSeries.map (κ : K →+* K') (τ f) := by
  show MvPowerSeries.map (κ : K →+* K') (τ (κ.symm (κ f))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem gaussNorm_map_of_isRestriction {σ : Type} {ζ : SeminormPoint k K} {ζ' : SeminormPoint k K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ)
    (F : MvPowerSeries σ K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ' (MvPowerSeries.map (κ : K →+* K') F) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ F := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm; congr 1; funext d
  rw [MvPowerSeries.coeff_map, toFun_apply_eq_of_isRestriction κ h]; simp

theorem hasTaylorFamily_mapSubalgebra {π : IdealSheaf k K} {π' : IdealSheaf k K'} {R : Subalgebra k K} (hπ : π' (mapSubalgebra κ R) = (κ : K → K') '' π R)
    {P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} {P' : ∀ σ : Type, (K' → MvPowerSeries σ K') → Prop}
    (hP : ∀ σ (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K), P σ τ → P' σ (mapTaylor κ τ)) (h : HasTaylorFamily π R P) :
    HasTaylorFamily π' (mapSubalgebra κ R) P' := by
  obtain ⟨C, τ, h0, hT, hPτ⟩ := h
  refine ⟨mapLogCoord κ C hπ, mapTaylor κ τ, fun y => ?_, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, hP _ τ hPτ⟩
  · show constantCoeff (MvPowerSeries.map (κ : K →+* K') (τ (κ.symm y))) = y
    rw [MvPowerSeries.constantCoeff_map, h0]; simp
  · show MvPowerSeries.map (κ : K →+* K') (τ (κ.symm (κ (C.e i : K)))) =
      MvPowerSeries.C (κ (C.e i : K)) * (1 + MvPowerSeries.C 1 * X (Sum.inl i))
    rw [AlgEquiv.symm_apply_apply, hT.1 i]
    simp only [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl
  · show MvPowerSeries.map (κ : K →+* K') (τ (κ.symm (κ (C.y i)))) =
      MvPowerSeries.C (κ (C.y i)) + MvPowerSeries.C 1 * X (Sum.inr (Sum.inl i))
    rw [AlgEquiv.symm_apply_apply, hT.2.1 i]
    simp only [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl
  · show MvPowerSeries.map (κ : K →+* K') (τ (κ.symm (κ (C.W i)))) =
      MvPowerSeries.C (κ (C.W i)) + MvPowerSeries.C 1 * X (Sum.inr (Sum.inr i))
    rw [AlgEquiv.symm_apply_apply, hT.2.2 i]
    simp only [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end MapLogCoordinates

section MapIdealInvariants

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem isLogRegularAtCenter_mapIdeal (hB : SubalgebraSpecProperties k) {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'} (hF : FramesCorrespond F F' κ)
    {ζ : SeminormPoint k K} {ζ' : SeminormPoint k K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {s : IdealSheaf k K} (hg : IsLogRegularAtCenter F s ζ) :
    IsLogRegularAtCenter F' (mapIdeal κ s) ζ' := by
  obtain ⟨R, ⟨hR, hc⟩, ⟨C⟩⟩ := hg
  refine ⟨mapSubalgebra κ R, ⟨?_, (hasCenter_mapSubalgebra_iff κ h).2 hc⟩, ⟨mapLogCoord κ C ?_⟩⟩
  · rw [hF.X]
    exact mapSubalgebra_mem_normalizedBlowup κ hB hR
  · rw [hF.pullback_boundaryIdeal, mapIdeal_mapSubalgebra]

theorem modelControlsIdealAt_mapIdeal (hB : SubalgebraSpecProperties k) {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'} (hF : FramesCorrespond F F' κ)
    {ζ : SeminormPoint k K} {ζ' : SeminormPoint k K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {I J : IdealSheaf k K} (hp : ModelControlsIdealAt F I J ζ) :
    ModelControlsIdealAt F' (mapIdeal κ I) (mapIdeal κ J) ζ' := by
  obtain ⟨R, hR, hc, hT⟩ := hp
  refine ⟨mapSubalgebra κ R, ?_, (hasCenter_mapSubalgebra_iff κ h).2 hc, ?_⟩
  · rw [hF.X]
    exact mapSubalgebra_mem_normalizedBlowup κ hB hR
  · refine hasTaylorFamily_mapSubalgebra κ (by rw [hF.pullback_boundaryIdeal, mapIdeal_mapSubalgebra]) (fun σ τ hτ f hf => ?_) hT
    rw [hF.X, ← mapIdeal_pullback, mapIdeal_mapSubalgebra, mem_image_iff_symm_mem] at hf
    have hx := hτ _ hf
    have e := mapTaylor_apply κ τ (κ.symm f)
    simp only [AlgEquiv.apply_symm_apply] at e
    rw [e, gaussNorm_map_of_isRestriction κ h, hF.X, idealNorm_mapSpace κ h]
    exact hx

theorem isInvariantUnderUnitBall_mapIdeal (hL : BallAppending.CommutativeAlgebraHypotheses k) {B B' : LocalizedFrame k} (κ : B.K ≃ₐ[k] B'.K) (hF : FramesCorrespond B.F B'.F κ)
    {ζ : B.Point} {ζ' : B'.Point} (h : IsRestriction (κ : B.K →ₐ[k] B'.K) ζ' ζ) {s : IdealSheaf k B.K} (hs : IsInvariantUnderUnitBall B s ζ) :
    IsInvariantUnderUnitBall B' (mapIdeal κ s) ζ' := by
  refine ⟨isLogRegularAtCenter_mapIdeal κ hL.base hF h hs.1, fun J' hJ' => ?_⟩
  have hJ : B.F.IsAdmissibleIdeal B.space (mapIdeal κ.symm J') := isAdmissibleIdeal_mapIdeal κ.symm hL.base hL.grad hF.symm hJ'
  have hp := modelControlsIdealAt_mapIdeal κ hL.base hF h (hs.2 _ hJ)
  have e : mapIdeal κ (mapIdeal κ.symm J') = J' := by
    have hs' := mapIdeal_symm_mapIdeal κ.symm J'
    simpa using hs'
  rw [e] at hp
  exact hp

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end MapIdealInvariants

end MapIdealInvariants

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K₁ K₂ : Type u} [Field k] [Field K] [Algebra k K] [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]
variable (κ : K₁ ≃ₐ[k] K₂) {ι ι' : Type} (e : ι ≃ ι') {i : K →ₐ[k] K₁} {i' : K →ₐ[k] K₂} {v : ι → K₁} {v' : ι' → K₂}

theorem mapSubalgebra_map (hi : ∀ f, κ (i f) = i' f) (R : Subalgebra k K) : mapSubalgebra κ (R.map i) = R.map i' := by
  unfold mapSubalgebra; rw [Subalgebra.map_map]; congr 1; ext f; exact hi f

theorem dominates_mapSubalgebra_map_iff (hi : ∀ f, κ (i f) = i' f) {R' : Subalgebra k K₁} {R : Subalgebra k K} :
    Dominates (mapSubalgebra κ R') (R.map i') ↔ Dominates R' (R.map i) := by
  rw [← mapSubalgebra_map κ hi, dominates_mapSubalgebra_iff]

theorem mapSubalgebra_mem_monomialCube_iff (hB : SubalgebraSpecProperties k) (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) (V : BirationalSpace k K)
    (π : IdealSheaf k K) (N : ι → ℕ) {R' : Subalgebra k K₁} :
    mapSubalgebra κ R' ∈ monomialCube i' V π v' (fun a => N (e.symm a)) ↔ R' ∈ monomialCube i V π v N := by
  unfold monomialCube
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun R => and_congr_right fun _ => and_congr (dominates_mapSubalgebra_map_iff κ hi) ?_
  rw [← mapSubalgebra_mem_spec_iff κ hB, mapSubalgebra_normalization κ hB, mapSubalgebra_adjoin]
  suffices hS : (κ : K₁ → K₂) '' ((R.map i : Set K₁) ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) R) =
      (R.map i' : Set K₂) ∪ Set.range v' ∪ ⋃ a, (fun f => i' f / v' a) '' powIdeal π (N (e.symm a)) R by
    rw [hS]
  rw [Set.image_union, Set.image_union, ← coe_mapSubalgebra, mapSubalgebra_map κ hi, Set.image_iUnion]
  congr 1
  · congr 1
    ext y; simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨e a, (hv a).symm⟩
    · rintro ⟨a', rfl⟩; exact ⟨v (e.symm a'), ⟨_, rfl⟩, by rw [hv]; simp⟩
  · ext y; simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨a, _, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨e a, f, by simpa using hf, by rw [map_div₀, hi, hv]⟩
    · rintro ⟨a', f, hf, rfl⟩
      exact ⟨e.symm a', _, ⟨f, hf, rfl⟩, by rw [map_div₀, hi, hv]; simp⟩

theorem pullbackIdeal_mapSubalgebra (hi : ∀ f, κ (i f) = i' f) (V : BirationalSpace k K) (J : IdealSheaf k K) (R' : Subalgebra k K₁) :
    pullbackIdeal i' V J (mapSubalgebra κ R') = (κ : K₁ → K₂) '' pullbackIdeal i V J R' := by
  unfold pullbackIdeal; rw [image_spanIn]; congr 1
  ext y; simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨R, hR, hd, f, hf, rfl⟩
    exact ⟨i f, ⟨R, hR, (dominates_mapSubalgebra_map_iff κ hi).1 hd, f, hf, rfl⟩, hi f⟩
  · rintro ⟨_, ⟨R, hR, hd, f, hf, rfl⟩, rfl⟩
    exact ⟨R, hR, (dominates_mapSubalgebra_map_iff κ hi).2 hd, f, hf, hi f⟩

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_mem_component_eq_mul_prod_zpow_of_isHomogeneous (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hcube : IsCube A B i v N) {t : B.K} (ht : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G t) :
    ∃ l, ∃ g ∈ A.F.G.pc l, ∃ n : ι → ℤ, t = i g * ∏ a, v a ^ n a := by
  obtain ⟨σ, hwt⟩ := hcube.wt
  have hq := (hCubeGradingCharacterization i ι v N A.F.G B.F.G σ ⟨hcube.pos, hcube.indep, hcube.gen⟩ hwt).1
  obtain ⟨l', hl'⟩ := ht
  let l : Fin A.j → ℤ := fun j => l' (σ.symm (Sum.inl j))
  let n : ι → ℤ := fun a => l' (σ.symm (Sum.inr a))
  have hle : (fun b => Sum.elim l n (σ b)) = l' := by
    funext b
    rcases h : σ b with j | a
    · show l' (σ.symm (Sum.inl j)) = l' b; rw [← h, Equiv.symm_apply_apply]
    · show l' (σ.symm (Sum.inr a)) = l' b; rw [← h, Equiv.symm_apply_apply]
  have h2 : t ∈ (B.F.G.pc (fun b => Sum.elim l n (σ b)) : Set B.K) := by rw [hle]; exact hl'
  rw [hq l n] at h2
  obtain ⟨f, hf, rfl⟩ := h2
  exact ⟨l, f, hf, n, rfl⟩

theorem isHomogeneous_apply_of_isCube (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) {A B B' : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {i' : A.K →ₐ[k] B'.K}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] {v : ι → B.K} {v' : ι' → B'.K} {N : ι → ℕ} {N' : ι' → ℕ}
    (hcube : IsCube A B i v N) (hcube' : IsCube A B' i' v' N') (κ : B.K ≃ₐ[k] B'.K) (e : ι ≃ ι')
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) {x : B.K} (hx : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G x) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B'.F.G (κ x) := by
  obtain ⟨l, g, hg, n, rfl⟩ := exists_mem_component_eq_mul_prod_zpow_of_isHomogeneous hCubeGradingCharacterization hcube hx
  obtain ⟨σ', hwt'⟩ := hcube'.wt
  have h := hwt' l (fun a' => n (e.symm a')) g hg
  have eq : κ (i g * ∏ a, v a ^ n a) = i' g * ∏ a', v' a' ^ n (e.symm a') := by
    rw [map_mul, hi, map_prod]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_zpow₀, hv]; simp
  unfold BirationalSubalgebras.IsHomogeneous; exact ⟨_, by rw [eq]; exact h⟩

theorem framesCorrespond_of_isCube (hL : BallAppending.CommutativeAlgebraHypotheses k) (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) {A B B' : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {i' : A.K →ₐ[k] B'.K}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] {v : ι → B.K} {v' : ι' → B'.K} {N : ι → ℕ}
    (hcube : IsCube A B i v N) (κ : B.K ≃ₐ[k] B'.K) (e : ι ≃ ι')
    (hcube' : IsCube A B' i' v' (fun a => N (e.symm a)))
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) : FramesCorrespond B.F B'.F κ := by
  have hX : B'.F.X = mapSpace κ B.F.X := by
    ext R'
    rw [hcube'.X_eq, hcube.X_eq]
    have h := mapSubalgebra_mem_monomialCube_iff κ e hL.base hi hv A.F.X A.F.π N (R' := mapSubalgebra κ.symm R')
    rw [mapSubalgebra_mapSubalgebra_symm] at h
    exact h
  refine ⟨hX, fun R hR => ?_, fun x => ⟨fun h => isHomogeneous_apply_of_isCube hCubeGradingCharacterization hcube hcube' κ e hi hv h, fun h => ?_⟩⟩
  · have hR' : mapSubalgebra κ R ∈ B'.F.X := by rw [hX]; exact (mapSubalgebra_mem_mapSpace_iff κ).2 hR
    rw [hcube'.π_eq _ hR', hcube.π_eq _ hR, pullbackIdeal_mapSubalgebra κ hi]
  · have := isHomogeneous_apply_of_isCube hCubeGradingCharacterization hcube' hcube κ.symm e.symm (fun f => by rw [← hi]; simp)
      (fun a' => by have := hv (e.symm a'); rw [Equiv.apply_symm_apply] at this; rw [← this]; simp) h
    simpa using this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
