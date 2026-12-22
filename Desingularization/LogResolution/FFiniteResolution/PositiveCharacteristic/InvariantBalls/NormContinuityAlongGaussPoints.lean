module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.FiniteCenters
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MonomialCube

@[expose] public section

section AlgebraicIndependentEvaluation

section MapIntegralClosureIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

theorem exists_of_forall₂_of_forall₂ {α β γ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {l₁ : List α} {l₂ : List β} {l₃ : List γ}
    (h₁ : List.Forall₂ P l₁ l₂) (h₂ : List.Forall₂ Q l₁ l₃) : ∀ z ∈ l₃, ∃ x y, y ∈ l₂ ∧ P x y ∧ Q x z := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; intro z hz; cases hz
  | @cons a b l₁ l₂ hab _ ih =>
    cases h₂ with
    | cons hac h₂' =>
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨a, b, List.mem_cons_self, hab, hac⟩
      · obtain ⟨x, y, hy, h1, h2⟩ := ih h₂' z hz
        exact ⟨x, y, List.mem_cons_of_mem _ hy, h1, h2⟩

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem mem_integralClosureIdeal_mapSubalgebra_iff (hI : IntegralClosureProperties k) {R : Subalgebra k K} {I : Set K} {x : K} :
    κ x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (mapSubalgebra κ R) ((κ : K → K') '' I) ↔ x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
  rw [hI.val, hI.val]
  constructor
  · intro H O hO hRO
    have := H (mapSubalgebra κ O) ((isValuationSubalgebra_mapSubalgebra_iff κ).2 hO) ((mapSubalgebra_le_mapSubalgebra_iff κ).2 hRO)
    rw [mem_spanIn_mapSubalgebra_image] at this; simpa using this
  · intro H O' hO' hRO'
    have h1 := H (mapSubalgebra κ.symm O') ((isValuationSubalgebra_mapSubalgebra_iff κ.symm).2 hO')
      (by rw [← mapSubalgebra_le_mapSubalgebra_iff κ, mapSubalgebra_mapSubalgebra_symm]; exact hRO')
    have h2 : κ x ∈ spanIn (mapSubalgebra κ (mapSubalgebra κ.symm O')) ((κ : K → K') '' I) := by
      rw [mem_spanIn_mapSubalgebra_image]; simpa using h1
    rwa [mapSubalgebra_mapSubalgebra_symm] at h2

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K K₁ K₂ : Type u} [Field K] [Algebra k K] [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]

theorem exists_numVars_eq_coeff_expansion_map (hPowerSeriesHomExtensionLaws : BallFamilies.PowerSeriesHomExtensionLaws k) (κ : K₁ ≃ₐ[k] K₂) {ι ι' : Type} (e : ι ≃ ι') {i : K →ₐ[k] K₁}
    {i' : K →ₐ[k] K₂} {v : ι → K₁} {v' : ι' → K₂}
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) {pA : LocalPresentation k K} {p : LocalPresentation k K₁} {p' : LocalPresentation k K₂}
    (hp : InducesFixingVariables i v pA p) (hp' : InducesFixingVariables i' v' pA p') :
    ∃ h : p'.N = p.N, ∀ x d, coeff d (p'.τ (κ x)) = κ (coeff (Finsupp.equivMapDomain (finCongr h) d) (p.τ x)) := by
  obtain ⟨⟨h1, -, -, hc1⟩, hv1⟩ := hp
  obtain ⟨⟨h2, -, -, hc2⟩, hv2⟩ := hp'
  rcases pA with ⟨N0, τ0, id0, T0, ε0, fix0⟩
  rcases p with ⟨N1, τ1, id1, T1, ε1, fix1⟩
  rcases p' with ⟨N2, τ2, id2, T2, ε2, fix2⟩
  dsimp only at h1 h2 hc1 hc2 hv1 hv2 ⊢
  subst h1 h2
  refine ⟨rfl, ?_⟩
  have : ∀ σ : Type, IsDomain (MvPowerSeries σ K₂) := fun _ => NoZeroDivisors.to_isDomain _
  have hgenv : ∀ f ∈ Set.range i ∪ Set.range v,
      τ2 (κ f) = MvPowerSeries.map (κ : K₁ →+* K₂) (τ1 f) := by
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · ext d
      rw [MvPowerSeries.coeff_map, hi]
      have e2 := (hc2 ⟨f, trivial⟩ d).2
      have e1 := (hc1 ⟨f, trivial⟩ d).2
      simp only [AlgHom.comp_apply, Subalgebra.coe_val] at e1 e2
      rw [e2, e1]
      simp [hi]
    · rw [hv, hv2, hv1, MvPowerSeries.map_C]
      simp [hv]
  have hΦ : ∀ x, τ2 (κ x) = MvPowerSeries.map (κ : K₁ →+* K₂) (τ1 x) := fun x =>
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension.ringHom_eqOn_adjoin (Set.range i ∪ Set.range v)
      ((τ2 : K₂ →+* MvPowerSeries (Fin N2) K₂).comp (κ : K₁ →+* K₂))
      ((MvPowerSeries.map (κ : K₁ →+* K₂)).comp (τ1 : K₁ →+* MvPowerSeries (Fin N2) K₁))
      (fun c => by rw [← i.commutes c]; exact hgenv _ (Or.inl ⟨_, rfl⟩)) hgenv x (by rw [hgen]; trivial)
  intro x d
  have := congrArg (coeff d) (hΦ x)
  rw [MvPowerSeries.coeff_map] at this
  simpa using this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end MapIntegralClosureIdeal

section MapIdealStability

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_mapIdeal (hL : BallAppending.CommutativeAlgebraHypotheses k) (hPowerSeriesHomExtensionLaws : BallFamilies.PowerSeriesHomExtensionLaws k) (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) {A B B' : LocalizedFrame k} {i : A.K →ₐ[k] B.K}
    {i' : A.K →ₐ[k] B'.K} {ι ι' : Type} [Fintype ι] [Fintype ι'] {v : ι → B.K} {v' : ι' → B'.K} {N : ι → ℕ}
    (hcube : IsCube A B i v N) (κ : B.K ≃ₐ[k] B'.K) (e : ι ≃ ι')
    (hcube' : IsCube A B' i' v' (fun a => N (e.symm a)))
    (hi : ∀ f, κ (i f) = i' f) (hv : ∀ a, κ (v a) = v' (e a)) {s : IdealSheaf k B.K} (hs : B.IsStable s) :
    B'.IsStable (mapIdeal κ s) := by
  have hF := framesCorrespond_of_isCube hL hCubeGradingCharacterization hcube κ e hcube' hi hv
  refine ⟨isAdmissibleIdeal_mapIdeal κ hL.base hL.grad hF hs.1, fun m' hm' => ?_⟩
  obtain ⟨mA, m, hm, hP, hQ⟩ := exists_of_forall₂_of_forall₂ hcube.lifts hcube'.lifts m' hm'
  intro R' hR' p' hp' f' hf' d
  obtain ⟨pA, hpA, hind'⟩ := (hQ R' hR').1 p' hp'
  have hR : mapSubalgebra κ.symm R' ∈ B.F.X := by
    have hX := hR'
    rw [hF.X] at hX
    exact hX
  have hcom : (mapSubalgebra κ.symm R').comap i = R'.comap i' := by
    ext x
    rw [Subalgebra.mem_comap, Subalgebra.mem_comap, mem_mapSubalgebra]
    simp [hi]
  obtain ⟨p, hp, hind⟩ := (hP _ hR).2 pA (by rw [hcom]; exact hpA)
  have stab := hs.2 m hm _ hR p hp
  have hf'' : κ.symm f' ∈ s (mapSubalgebra κ.symm R') := (mem_mapIdeal κ).1 hf'
  obtain ⟨h, hc⟩ := exists_numVars_eq_coeff_expansion_map hPowerSeriesHomExtensionLaws κ e hcube.gen hi hv hind hind'
  have hx := stab _ hf'' (Finsupp.equivMapDomain (finCongr h) d)
  rw [← AlgEquiv.apply_symm_apply κ f', hc]
  have e1 : R' = mapSubalgebra κ (mapSubalgebra κ.symm R') := (mapSubalgebra_mapSubalgebra_symm κ R').symm
  rw [e1, mapIdeal_mapSubalgebra, mem_integralClosureIdeal_mapSubalgebra_iff κ hL.icl]
  exact hx

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end MapIdealStability

section AlgebraicIndependentEvaluation

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem eval₂Hom_injective_of_algebraicIndependent {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (hV : AlgebraicIndependent i.fieldRange v) :
    Function.Injective (MvPolynomial.eval₂Hom (i : K →+* K') v) := by
  let g : K →+* i.fieldRange :=
    { toFun := fun f => ⟨i f, (AlgHom.mem_fieldRange).2 ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun a b => Subtype.ext (map_mul i a b)
      map_zero' := Subtype.ext (map_zero i)
      map_add' := fun a b => Subtype.ext (map_add i a b) }
  have hg : Function.Injective g := fun a b h => i.toRingHom.injective (congrArg Subtype.val h)
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : MvPolynomial.aeval v (MvPolynomial.map g P) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact hP
  have h2 := hV.eq_zero_of_aeval_eq_zero _ h1
  exact MvPolynomial.map_injective g hg (by rw [h2, map_zero])

theorem exists_eq_eval₂Hom_div_of_adjoin_eq_top {ι : Type} (i : K →ₐ[k] K') (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (x : K') : ∃ P Q : MvPolynomial ι K,
    x = MvPolynomial.eval₂Hom (i : K →+* K') v P / MvPolynomial.eval₂Hom (i : K →+* K') v Q := by
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hgen]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  have e : Set.range i = i '' ((⊤ : Subalgebra k K) : Set K) := by simp
  rw [e] at hr hs
  obtain ⟨P, -, rfl⟩ := exists_coeffsMem_eval₂_eq_of_mem_adjoin (S := ⊤) i v hr
  obtain ⟨Q, -, rfl⟩ := exists_coeffsMem_eval₂_eq_of_mem_adjoin (S := ⊤) i v hs
  exact ⟨P, Q, rfl⟩

theorem exists_algEquiv_of_algebraicIndependent {K₂ : Type u} [Field K₂] [Algebra k K₂] {ι ι' : Type} (i : K →ₐ[k] K') (v : ι → K')
    (i' : K →ₐ[k] K₂) (v' : ι' → K₂) (e : ι ≃ ι')
    (hind : AlgebraicIndependent i.fieldRange v) (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (hind' : AlgebraicIndependent i'.fieldRange v')
    (hgen' : IntermediateField.adjoin k (Set.range i' ∪ Set.range v') = ⊤) :
    ∃ κ : K' ≃ₐ[k] K₂, (∀ f, κ (i f) = i' f) ∧ ∀ a, κ (v a) = v' (e a) := by
  classical
  let φ : MvPolynomial ι K →+* K' := MvPolynomial.eval₂Hom (i : K →+* K') v
  let φ' : MvPolynomial ι K →+* K₂ := MvPolynomial.eval₂Hom (i' : K →+* K₂) (fun a => v' (e a))
  have hφ : Function.Injective φ := eval₂Hom_injective_of_algebraicIndependent i v hind
  have hφ' : Function.Injective φ' := eval₂Hom_injective_of_algebraicIndependent i' _ (hind'.comp e e.injective)
  letI : Algebra (MvPolynomial ι K) K' := φ.toAlgebra
  letI : Algebra (MvPolynomial ι K) K₂ := φ'.toAlgebra
  haveI : FaithfulSMul (MvPolynomial ι K) K' := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  haveI : FaithfulSMul (MvPolynomial ι K) K₂ := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ'
  have hgen'' : IntermediateField.adjoin k (Set.range i' ∪ Set.range (fun a => v' (e a))) = ⊤ := by
    rw [← hgen']; congr 2; ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨a, h⟩ => ⟨e a, h⟩, fun ⟨a', h⟩ => ⟨e.symm a', by simpa using h⟩⟩
  haveI : IsFractionRing (MvPolynomial ι K) K' := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨P, Q, h⟩ := exists_eq_eval₂Hom_div_of_adjoin_eq_top i v hgen z; exact ⟨P, Q, h⟩
  haveI : IsFractionRing (MvPolynomial ι K) K₂ := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨P, Q, h⟩ := exists_eq_eval₂Hom_div_of_adjoin_eq_top i' _ hgen'' z; exact ⟨P, Q, h⟩
  let κR : K' ≃ₐ[MvPolynomial ι K] K₂ := IsLocalization.algEquiv (nonZeroDivisors (MvPolynomial ι K)) K' K₂
  have hκ : ∀ P, κR (φ P) = φ' P := fun P => κR.commutes P
  have hi : ∀ f, κR (i f) = i' f := by
    intro f
    have := hκ (MvPolynomial.C f)
    simpa [φ, φ'] using this
  refine ⟨AlgEquiv.ofRingEquiv (f := κR.toRingEquiv) fun c => ?_, hi, fun a => ?_⟩
  · show κR (algebraMap k K' c) = algebraMap k K₂ c
    rw [← i.commutes, hi, i'.commutes]
  · show κR (v a) = v' (e a)
    have := hκ (MvPolynomial.X a)
    simpa [φ, φ'] using this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end AlgebraicIndependentEvaluation

end AlgebraicIndependentEvaluation

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem normContinuousAlongGaussPoints_of_gaussPointsOfCubes (hL : BallAppending.CommutativeAlgebraHypotheses k) (hGC : GaussPointsOfCubes k) (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) : NormContinuousAlongGaussPoints k := by
  intro A B i ι _ v N hcube η hη ζ S hG
  refine ⟨?_, ?_⟩
  · intro J hJ
    exact NormContinuousAlongGaussPoints.continuousOn_idealNorm_radiusBox hL hGC A B i ι v N hcube η hη ζ hG J hJ
  · intro s hs
    exact NormContinuousAlongGaussPoints.finite_setOf_isCenterOnModel_radiusBox hL hCubeGradingCharacterization A B i ι v N hcube η hη ζ hG s hs

theorem cubeUniqueUpToRelabelling_of_cubeGradingCharacterization (hL : BallAppending.CommutativeAlgebraHypotheses k) (hPowerSeriesHomExtensionLaws : BallFamilies.PowerSeriesHomExtensionLaws k) (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) : CubeUniqueUpToRelabelling k := by
  intro A B i ι _ v N hcube B' i' ι' _ v' e hcube'
  obtain ⟨κ, hi, hv⟩ :=
    NormContinuousAlongGaussPoints.exists_algEquiv_of_algebraicIndependent i v i' v' e hcube.indep hcube.gen hcube'.indep hcube'.gen
  have hF := NormContinuousAlongGaussPoints.framesCorrespond_of_isCube hL hCubeGradingCharacterization hcube κ e hcube' hi hv
  refine ⟨κ, hi, hv, ?_⟩
  intro s hs
  refine ⟨NormContinuousAlongGaussPoints.mapIdeal κ s, NormContinuousAlongGaussPoints.isStable_mapIdeal hL hPowerSeriesHomExtensionLaws hCubeGradingCharacterization hcube κ e hcube' hi hv hs, ?_⟩
  intro ζ ζ' h hsa
  exact NormContinuousAlongGaussPoints.isInvariantUnderUnitBall_mapIdeal hL κ hF h hsa

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
