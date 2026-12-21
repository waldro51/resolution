module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussNormBoundedOnPolydisc
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension

@[expose] public section

section GaussPointOfGaussExtension

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem radiusPow_eq_prod (c : ι → ℝ) (d : ι →₀ ℕ) : radiusPow c d = ∏ a ∈ d.support, c a ^ d a := rfl

theorem isBoundedOnPolydisc_of_mem_adjoin (hGaussBoundRules : GaussBoundRules k) {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint k K} {ζ : SeminormPoint k K'}
    (hG : IsGaussExtension i v c η ζ) {σ : Type} (τ' : PowerSeriesHom k K' σ)
    (h1 : ∀ f ∈ η.R, IsBoundedOnPolydisc ζ (fun _ => 1) (τ' (i f)) (η.v f)) (h2 : ∀ a, IsBoundedOnPolydisc ζ (fun _ => 1) (τ' (v a)) (c a)) :
    ∀ x ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), IsBoundedOnPolydisc ζ (fun _ => 1) (τ' x) (ζ.v x) := by
  intro x hx
  obtain ⟨P, hP, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin η.R i v hx
  have hρ : ∀ _ : σ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hval := hG.2.2.2 P hP
  rw [MvPolynomial.eval₂_eq, map_sum]
  refine isBoundedOnPolydisc_sum hGaussBoundRules hρ _ _ (ζ.nonneg _) fun d _ => ?_
  rw [map_mul, map_prod]
  have hp : IsBoundedOnPolydisc ζ (fun _ => 1) (∏ a ∈ d.support, τ' (v a ^ d a)) (∏ a ∈ d.support, c a ^ d a) :=
    isBoundedOnPolydisc_prod hGaussBoundRules hρ _ _ _ fun a _ => by rw [map_pow]; exact isBoundedOnPolydisc_pow hGaussBoundRules hρ (h2 a) _
  have hm := hGaussBoundRules.mul hρ (h1 _ (hP d)) hp
  refine hGaussBoundRules.mono hm (fun s => ⟨hρ s, le_rfl⟩) ?_
  have h := hval d
  rw [radiusPow_eq_prod, MvPolynomial.eval₂_eq] at h
  exact h
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isInvariantUnderUnitPolydisc_of_gaussNorm_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFc : BallAppending.FamilyHypotheses k) (hGaussBoundRules : GaussBoundRules k) (A : LocalizedFrame k) (η : A.Point) (R : Subalgebra k A.K)
    (hR : R ∈ A.space) (hηc : η.HasCenterOn R) (hηX : η.R ∈ A.space) (l : List (LocalPresentation k A.K)) (hl : A.c.IsPresentationWordAt R l)
    (hg : ∀ f ∈ R, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η ((wordExpansion l).τ f)) (τh : PowerSeriesHom k A.K (wordExpansion l).σ) (hτ : ∀ f, τh f = (wordExpansion l).τ f)
    (hm : IsConstantCoeffSection τh) : IsInvariantUnderUnitPolydisc η τh := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hkeep : Preserves (wordExpansion l).τ (R : Set A.K) := hFc.seriesExpansion_exists.word_keeps l R.zero_mem fun p hp =>
    (hFc.chainProperties.mapsCoeffsInto_of_isMember A.c hX A.F.inv hR ((hFc.chainProperties.word_ok A.c hR hl).1 p hp)).1
  have hloc : IsLocalizationOf R η.R :=
    (hL.base.spec_iff.1 ((hL.var.gen hX hR).2 ⟨hηX, hηc.1⟩)).2
  refine hGaussBoundRules.frac τh (fun _ => zero_le_one) hm hloc fun f hf => ?_
  rw [hτ]
  exact isBoundedOnPolydisc_of_gaussNorm_eq hGaussBoundRules hηc (hkeep f hf) (hg f hf)

theorem coeff_renameVars_eq_zero_or_exists {K : Type u} [Field K] {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K) (d' : σ' →₀ ℕ) :
    coeff d' (renameVars e F) = 0 ∨ ∃ d₀, coeff d' (renameVars e F) = coeff d₀ F := by
  unfold renameVars
  rw [show ∀ g : (σ' →₀ ℕ) → K, coeff d' (g : MvPowerSeries σ' K) = g d' from fun g => rfl]
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem isGaussPoint_of_isGaussExtension (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFc : BallAppending.FamilyHypotheses k) (hGaussBoundRules : GaussBoundRules k) (hGE : GaussExtensionProperties k) (hW : BallFamilies.CubeWordsExist k)
    (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N)
    (η : A.Point) (ζ : B.Point) (c : ι → ℝ) (hη : η ∈ A.F.tube A.space) (hcb : ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1)
    (hG : IsGaussExtension i v c η ζ) (hisG : IsGaussPoint A η) : IsGaussPoint B ζ := by
  obtain ⟨htube, hcen⟩ := mem_tube_and_exists_center_of_isGaussExtension hL hGE A B i ι v N hc η ζ c hη hcb hG
  obtain ⟨-, R, hR, hηc, -, hηX, l, hl, hg⟩ := hisG
  obtain ⟨R', hR', hζc, hdom, -⟩ := hcen R hR hηc
  obtain ⟨l', hl', e, e', -, -, -, hτi, hτv⟩ := hW A B i ι v N hc R' hR' R hR hdom l hl
  obtain ⟨τh, hτh, hmh⟩ := hFc.seriesExpansion_exists.word_hom l
  obtain ⟨τh', hτh', hmh'⟩ := hFc.seriesExpansion_exists.word_hom l'
  have hfixA : IsInvariantUnderUnitPolydisc η τh := isInvariantUnderUnitPolydisc_of_gaussNorm_eq hL hFc hGaussBoundRules A η R hR hηc hηX l hl hg τh hτh hmh
  have hρ : ∀ _ : (wordExpansion l').σ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hiR : ∀ f ∈ η.R, i f ∈ ζ.R := fun f hf => by rw [hG.1.1] at hf; exact hf
  have h1 : ∀ f ∈ η.R, IsBoundedOnPolydisc ζ (fun _ => 1) (τh' (i f)) (η.v f) := by
    intro f hf
    rw [hτh', hτi, ← hτh]
    have hb := hfixA f hf
    refine ⟨fun d' => ?_, fun d' => ?_⟩
    · rcases coeff_renameVars_eq_zero_or_exists e (MvPowerSeries.map i.toRingHom (τh f)) d' with h | ⟨d₀, h⟩
      · rw [h]; exact ζ.R.zero_mem
      · rw [h, MvPowerSeries.coeff_map]; exact hiR _ (hb.1 d₀)
    · rw [radiusPow_one hGaussBoundRules, mul_one]
      rcases coeff_renameVars_eq_zero_or_exists e (MvPowerSeries.map i.toRingHom (τh f)) d' with h | ⟨d₀, h⟩
      · rw [h, apply_zero]; exact η.nonneg f
      · rw [h, MvPowerSeries.coeff_map]
        have h4 := hb.2 d₀
        rw [radiusPow_one hGaussBoundRules, mul_one] at h4
        show ζ.v (i _) ≤ _
        rw [← hG.1.2]; exact h4
  have h2 : ∀ a, IsBoundedOnPolydisc ζ (fun _ => 1) (τh' (v a)) (c a) := by
    intro a
    rw [hτh', hτv]
    have hva : v a ∈ ζ.R := hG.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
    have h3 := hGaussBoundRules.mul hρ ((hGaussBoundRules.const hρ).1 (v a) hva)
      (hGaussBoundRules.add hρ (isBoundedOnPolydisc_one hGaussBoundRules ζ hρ) ((hGaussBoundRules.const hρ).2 (e' a))).1
    rwa [hG.2.2.1 a, mul_one] at h3
  have hfix : IsInvariantUnderUnitPolydisc ζ τh' := hGaussBoundRules.frac τh' hρ hmh' hG.2.1 (isBoundedOnPolydisc_of_mem_adjoin hGaussBoundRules hG τh' h1 h2)
  refine ⟨htube, R', hR', hζc, hζc.1, htube.1, l', hl', fun f hf => ?_⟩
  rw [← hτh']
  exact (gaussNorm_eq_of_isBoundedOnPolydisc hGaussBoundRules (hfix f (hζc.1 hf)) (hmh' f)).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end GaussPointOfGaussExtension

section EmptyChain

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pullback_congr {W : BirationalSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) : pullback W I = pullback W J := by
  funext S
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem idealNorm_congr {W : BirationalSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem isAdmissibleIdeal_congr {j : ℕ} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K} {I J : IdealSheaf k K} (hI : F.IsAdmissibleIdeal W I)
    (h : ∀ R ∈ W, I R = J R) : F.IsAdmissibleIdeal W J := by
  refine ⟨fun A hA hAW => ?_, fun A hA hAi hAW => ?_, fun R hR => ?_⟩
  · obtain ⟨S, hS, hSA, hne, hJ⟩ := hI.1 A hA hAW
    exact ⟨S, hS, hSA, hne, fun R hR => (h R (hAW hR)).symm.trans (hJ R hR)⟩
  · obtain ⟨S, hSA, hhom, hJ⟩ := hI.2.1 A hA hAi hAW
    exact ⟨S, hSA, hhom, fun R hR => (h R (hAW hR)).symm.trans (hJ R hR)⟩
  · rw [← h R hR]
    exact hI.2.2 R hR

theorem modelControlsIdealAt_congr [Desingularization.LogResolution.FFiniteCharPos k] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s I J : IdealSheaf k K} (h : ∀ R ∈ F.X, I R = J R)
    (w : SeminormPoint k K) : ModelControlsIdealAt F s I w ↔ ModelControlsIdealAt F s J w := by
  unfold ModelControlsIdealAt
  rw [pullback_congr h, idealNorm_congr h]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have hm : (⟨r, hr⟩ : R) • x ∈ Submodule.span R S := Submodule.smul_mem _ _ hx
  exact hm

theorem mulIdeal_principalIdeal (R : Subalgebra k K) (a b : K) : mulIdeal (principalIdeal a) (principalIdeal b) R = principalIdeal (a * b) R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro x ⟨x1, hx1, x2, hx2, rfl⟩
    obtain ⟨r1, hr1, rfl⟩ := mem_spanIn_singleton_iff.1 hx1
    obtain ⟨r2, hr2, rfl⟩ := mem_spanIn_singleton_iff.1 hx2
    exact mem_spanIn_singleton_iff.2 ⟨r1 * r2, R.mul_mem hr1 hr2, by ring⟩
  · apply spanIn_subset_of_subset_spanIn
    rintro x rfl
    exact subset_spanIn R _ ⟨a, subset_spanIn R _ rfl, b, subset_spanIn R _ rfl, rfl⟩

theorem principalIdeal_one (R : Subalgebra k K) : principalIdeal (1 : K) R = (R : Set K) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    rw [mul_one]
    exact hr
  · intro hx
    exact mem_spanIn_singleton_iff.2 ⟨x, hx, (mul_one x).symm⟩
end

section
variable {k : Type u} [Field k]

def emptyChain {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) (c : PresentationChain F F.X) : PresentationChain F F.X where
  tor := c.tor
  isTor := c.isTor
  M := []
  πst := fun m hm => absurd hm (by simp)
  rad := fun m hm => absurd hm (by simp)
  commT := fun m hm => absurd hm (by simp)
  comm := List.Pairwise.nil
  unit := fun m hm => absurd hm (by simp)
  rat := fun m hm => absurd hm (by simp)

def withEmptyChain (A : LocalizedFrame k) : LocalizedFrame k := { K := A.K, j := A.j, F := A.F, c := emptyChain A.F A.c, pp := A.pp }

theorem withEmptyChain_isStable_iff (A : LocalizedFrame k) (J : IdealSheaf k A.K) : (withEmptyChain A).IsStable J ↔ A.F.IsAdmissibleIdeal A.space J :=
  ⟨fun h => h.1, fun h => ⟨h, fun m hm => absurd hm (List.not_mem_nil (a := m))⟩⟩

theorem isCube_withEmptyChain {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCube (withEmptyChain A) (withEmptyChain B) i v N :=
  ⟨hc.pos, hc.indep, hc.gen, hc.X_eq, hc.π_eq, hc.wt, List.Forall₂.nil⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end EmptyChain

section MonomialIdealSum

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {A B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (J : (ι → ℕ) → IdealSheaf k A.K)

def monomial (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem spanIn_image_mul_monomial_eq_mulIdeal (R : Subalgebra k B.K) (a : ι → ℕ) :
    spanIn R ((fun g => g * monomial v a) '' pullbackIdeal i A.space (J a) R) = mulIdeal (pullbackIdeal i A.space (J a)) (principalIdeal (monomial v a)) R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro x ⟨g, hg, rfl⟩
    exact subset_spanIn R _ ⟨g, hg, monomial v a, subset_spanIn R _ rfl, rfl⟩
  · apply spanIn_subset_of_subset_spanIn
    rintro x ⟨x1, hx1, x2, hx2, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx2
    have : x1 * (r * monomial v a) = (r * x1) * monomial v a := by ring
    rw [this]
    exact subset_spanIn R _ ⟨r * x1, mul_mem_spanIn hr hx1, rfl⟩

theorem monomialIdealSum_singleton (R : Subalgebra k B.K) (a : ι → ℕ) :
    monomialIdealSum A B i v {a} J R = mulIdeal (pullbackIdeal i A.space (J a)) (principalIdeal (monomial v a)) R := by
  unfold monomialIdealSum
  rw [← spanIn_image_mul_monomial_eq_mulIdeal]
  congr 1
  ext x; simp [monomial]

theorem monomialIdealSum_cons (R : Subalgebra k B.K) (a : ι → ℕ) (D : Finset (ι → ℕ)) (h : a ∉ D) :
    monomialIdealSum A B i v (Finset.cons a D h) J R = addIdeal (mulIdeal (pullbackIdeal i A.space (J a)) (principalIdeal (monomial v a))) (monomialIdealSum A B i v D J) R := by
  show spanIn R _ = spanIn R (_ ∪ _)
  rw [← spanIn_image_mul_monomial_eq_mulIdeal]
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨d, hd, hxd⟩ := hx
    rcases Finset.mem_cons.1 hd with rfl | hd
    · exact subset_spanIn R _ (Or.inl (subset_spanIn R _ hxd))
    · exact subset_spanIn R _ (Or.inr (subset_spanIn R _ (Set.mem_biUnion hd hxd)))
  · apply spanIn_subset_of_subset_spanIn
    rintro x (hx | hx)
    · refine spanIn_subset_of_subset_spanIn (fun y hy => subset_spanIn R _ ?_) hx
      exact Set.mem_biUnion (Finset.mem_cons_self a D) hy
    · refine spanIn_subset_of_subset_spanIn (fun y hy => subset_spanIn R _ ?_) hx
      simp only [Set.mem_iUnion] at hy ⊢
      obtain ⟨d, hd, hyd⟩ := hy
      exact ⟨d, Finset.mem_cons.2 (Or.inr hd), hyd⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end MonomialIdealSum

section IdealNormIntegralClosure

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem idealNorm_eq_of_integralClosure_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {I J : IdealSheaf k K} (hI : IsCoherentIdeal W I) (hJ : IsCoherentIdeal W J) (h : ∀ R ∈ W, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) (w : SeminormPoint k K)
    (hw : ∃ R ∈ W, w.HasCenterOn R) : idealNorm W I w = idealNorm W J w := by
  rw [← (hL.valuation_point.norm_ops (I := I) (J := I) hW hI hI hw).2.2.2.1,
    ← (hL.valuation_point.norm_ops (I := J) (J := J) hW hJ hJ hw).2.2.2.1]
  exact idealNorm_congr (fun R hR => h R hR) w

theorem controlsIdeal_iff_of_integralClosure_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {s I J : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s)
    (hI : A.F.IsAdmissibleIdeal A.space I) (hJ : A.F.IsAdmissibleIdeal A.space J) (h : ∀ R ∈ A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hGd : IsLogRegularAtCenter A.F s w) : A.IsDominatedAt s I w ↔ A.IsDominatedAt s J w := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨R, hCn, hgood⟩ := hGd
  obtain ⟨η₁, hη₁, -, -, -, -, -, -, hB⟩ :=
    hC.ballPt A.K A.j A.F s A.pp hs w hw R hCn hgood 1 zero_le_one le_rfl
  have e1 : idealNorm A.F.X I w = idealNorm A.F.X J w := idealNorm_eq_of_integralClosure_eq hL hX hI.1 hJ.1 h w hw.2.2
  have e2 : ballSup A.F s I 1 w = ballSup A.F s J 1 w := by
    rw [← (hB I hI).1, ← (hB J hJ).1]
    exact idealNorm_eq_of_integralClosure_eq hL hX hI.1 hJ.1 h η₁ hη₁.2.2
  show ModelControlsIdealAt A.F s I w ↔ ModelControlsIdealAt A.F s J w
  rw [(hC.num A.K A.j A.F s I hs hI w hw).1, (hC.num A.K A.j A.F s J hs hJ w hw).1, e2]
  rw [e1]

theorem isAdmissibleIdeal_principalIdeal_monomial (hF : BallAppending.FamilyProperties k) (hC : BallAppending.OrderCalculus k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) (d : ι → ℕ) : B.F.IsAdmissibleIdeal B.space (principalIdeal (monomial v d)) := by
  have hc0 := isCube_withEmptyChain hc
  have hst := hC.see.st (withEmptyChain B)
  have hva : ∀ a, (withEmptyChain B).IsStable (principalIdeal (v a)) := fun a =>
    ((hF.cubeProperties (withEmptyChain A) (withEmptyChain B) i ι v N hc0).2.2.2.2.2.1 a).1
  have hone : B.F.IsAdmissibleIdeal B.space (principalIdeal (1 : B.K)) :=
    isAdmissibleIdeal_congr ((withEmptyChain_isStable_iff B _).1 hst.1) fun R _ => (principalIdeal_one R).symm
  have hpow : ∀ a (n : ℕ), B.F.IsAdmissibleIdeal B.space (principalIdeal (v a ^ n)) := by
    intro a n
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih =>
      exact isAdmissibleIdeal_congr ((withEmptyChain_isStable_iff B _).1 ((hst.2.2 _ _ ((withEmptyChain_isStable_iff B _).2 ih) (hva a)).1))
        fun R _ => by rw [pow_succ]; exact mulIdeal_principalIdeal R _ _
  have hprod : ∀ s : Finset ι, B.F.IsAdmissibleIdeal B.space (principalIdeal (∏ b ∈ s, v b ^ d b)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact hone
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isAdmissibleIdeal_congr ((withEmptyChain_isStable_iff B _).1 ((hst.2.2 _ _ ((withEmptyChain_isStable_iff B _).2 (hpow a (d a))) ((withEmptyChain_isStable_iff B _).2 ih)).1))
        fun R _ => mulIdeal_principalIdeal R _ _
  exact hprod Finset.univ

theorem isInvariantUnderUnitBall_pullbackIdeal_of_isCube (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyProperties k) (hC : BallAppending.OrderCalculus k) (hH : HomogeneousComponentsOfStableIdeal k)
    (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N)
    (s : IdealSheaf k A.K) (hs : A.F.IsAdmissibleIdeal A.space s) (η : A.Point) (ζ : B.Point) (hζt : ζ ∈ B.F.tube B.space)
    (hres : IsRestriction i ζ η) (hSA : IsInvariantUnderUnitBall A s η) : IsInvariantUnderUnitBall B (pullbackIdeal i A.space s) ζ := by
  have hc0 := isCube_withEmptyChain hc
  have hcf0 := hF.cubeProperties (withEmptyChain A) (withEmptyChain B) i ι v N hc0
  have hpullq : ∀ I : IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space I → B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space I) := fun I hI =>
    (withEmptyChain_isStable_iff B _).1 (hcf0.2.2.2.1 I ((withEmptyChain_isStable_iff A I).2 hI))
  have hs' : B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space s) := hpullq s hs
  have hGd : IsLogRegularAtCenter B.F (pullbackIdeal i A.space s) ζ := (hF.cubeGood A B i ι v N hc s hs ζ hζt η hres hSA.1).1
  refine ⟨hGd, fun J hJ => ?_⟩
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  have hXBo := isOpenIn_self hL.var hXB
  have hMB : B.F.IsNormalizedBlowup B.space := (hL.model.self B.F).1
  have hsee_pull : ∀ I : IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space I → B.IsDominatedAt (pullbackIdeal i A.space s) (pullbackIdeal i A.space I) ζ := fun I hI =>
    (hC.see.up (withEmptyChain A) (withEmptyChain B) i ι v N hc0 s I hs hI ζ hζt η hres hSA.1).2 (hSA.2 I hI)
  have hsee_mon : ∀ d : ι → ℕ, B.IsDominatedAt (pullbackIdeal i A.space s) (principalIdeal (monomial v d)) ζ := by
    intro d
    obtain ⟨R, hCn, -⟩ := id hGd
    refine hC.cn.pr_see B.pp hs' (isAdmissibleIdeal_principalIdeal_monomial hF hC hc d) hζt hGd ⟨R, hCn, monomial v d, ?_⟩
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom0⟩ := hCn.1
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset_spanIn
      rintro x ⟨R1, -, hd1, hx⟩
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
      exact mem_spanIn_singleton_iff.2 ⟨r, hd1.1 hr, rfl⟩
    · apply spanIn_subset_of_subset_spanIn
      rintro x rfl
      exact subset_spanIn R _ ⟨R0, hR0, hdom0, subset_spanIn R0 _ rfl⟩
  obtain ⟨D, Jd, n, hDne, hJd, hicl⟩ := hH (withEmptyChain A) (withEmptyChain B) i ι v N hc0 J ((withEmptyChain_isStable_iff B J).2 hJ)
  have hJdq : ∀ d, A.F.IsAdmissibleIdeal A.space (Jd d) := fun d => (withEmptyChain_isStable_iff A _).1 (hJd d)
  have hpiece : ∀ d, B.F.IsAdmissibleIdeal B.space (mulIdeal (pullbackIdeal i A.space (Jd d)) (principalIdeal (monomial v d))) ∧
      B.IsDominatedAt (pullbackIdeal i A.space s) (mulIdeal (pullbackIdeal i A.space (Jd d)) (principalIdeal (monomial v d))) ζ := fun d =>
    ⟨(hL.model.qops hMB hXBo (hpullq _ (hJdq d)) (isAdmissibleIdeal_principalIdeal_monomial hF hC hc d)).1,
     ((hC.see.ops B _ _ _ hs' (hpullq _ (hJdq d)) (isAdmissibleIdeal_principalIdeal_monomial hF hC hc d) ζ hζt).1).2
      ⟨hsee_pull _ (hJdq d), hsee_mon d⟩⟩
  have hind : ∀ D' : Finset (ι → ℕ), D'.Nonempty → B.F.IsAdmissibleIdeal B.space (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) ∧
      B.IsDominatedAt (pullbackIdeal i A.space s) (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) ζ := by
    intro D' hD'
    induction hD' using Finset.Nonempty.cons_induction with
    | singleton a =>
      have e : ∀ R ∈ B.F.X, mulIdeal (pullbackIdeal i A.space (Jd a)) (principalIdeal (monomial v a)) R = monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v {a} Jd R :=
        fun R _ => (monomialIdealSum_singleton (A := withEmptyChain A) (B := withEmptyChain B) i v Jd R a).symm
      exact ⟨isAdmissibleIdeal_congr (hpiece a).1 e, (modelControlsIdealAt_congr e ζ).1 (hpiece a).2⟩
    | cons a D' h hne ih =>
      have e : ∀ R ∈ B.F.X, addIdeal (mulIdeal (pullbackIdeal i A.space (Jd a)) (principalIdeal (monomial v a))) (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) R =
          monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v (Finset.cons a D' h) Jd R :=
        fun R _ => (monomialIdealSum_cons (A := withEmptyChain A) (B := withEmptyChain B) i v Jd R a D' h).symm
      have hq := (hL.model.qops hMB hXBo (hpiece a).1 ih.1).2.1
      have hse := ((hC.see.ops B _ _ _ hs' (hpiece a).1 ih.1 ζ hζt).2.1) (hpiece a).2 ih.2
      exact ⟨isAdmissibleIdeal_congr hq e, (modelControlsIdealAt_congr e ζ).1 hse⟩
  obtain ⟨hHq, hHs⟩ := hind D hDne
  have hmq : B.F.IsAdmissibleIdeal B.space (principalIdeal ((∏ b, v b) ^ n)) := by
    have := isAdmissibleIdeal_principalIdeal_monomial hF hC hc (fun _ => n)
    unfold monomial at this
    rwa [Finset.prod_pow] at this
  have hJm := (hL.model.qops hMB hXBo hJ hmq).1
  have hse2 : B.IsDominatedAt (pullbackIdeal i A.space s) (mulIdeal J (principalIdeal ((∏ b, v b) ^ n))) ζ :=
    (controlsIdeal_iff_of_integralClosure_eq hL hC B hs' hHq hJm hicl hζt hGd).1 hHs
  exact (((hC.see.ops B _ _ _ hs' hJ hmq ζ hζt).1).1 hse2).1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end IdealNormIntegralClosure
