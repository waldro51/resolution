import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GaussExtensionTube

section SpanInImage

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem toFun_zero (w : GlobalPresentations.SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem mem_and_toFun_le_of_mem_spanIn (w : GlobalPresentations.SeminormPoint k K) {R : Subalgebra k K} (hc : w.HasCenterOn R) {S : Set K} (hS : S ⊆ R) {t : ℝ}
    (ht : 0 ≤ t) (hv : ∀ s ∈ S, w.v s ≤ t) : ∀ f ∈ spanIn R S, f ∈ R ∧ w.v f ≤ t := by
  intro f hf
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, hv x hx⟩
  | zero => exact ⟨R.zero_mem, by rw [toFun_zero]; exact ht⟩
  | add x y _ _ hx hy =>
    exact ⟨R.add_mem hx.1 hy.1, (w.add _ (hc.1 hx.1) _ (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
    have e : a • x = (a : K) * x := rfl
    rw [e]
    refine ⟨R.mul_mem a.2 hx.1, ?_⟩
    rw [w.mul _ (hc.1 a.2) _ (hc.1 hx.1)]
    exact (mul_le_of_le_one_left (w.nonneg _) (hc.2 _ a.2).1).trans hx.2

theorem radicalIn_spanIn (R : Subalgebra k K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn spanIn
  rw [Submodule.span_eq]

theorem map_mem_spanIn_image (κ : K →ₐ[k] K') {O' : Subalgebra k K} {O : Subalgebra k K'} (h : ∀ x ∈ O', κ x ∈ O)
    {S : Set K} : ∀ x ∈ spanIn O' S, κ x ∈ spanIn O (κ '' S) := by
  intro x hx
  have hx' : x ∈ Submodule.span O' S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact (Submodule.span O (κ '' S)).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (Submodule.span O (κ '' S)).add_mem hx hy
  | smul a y _ hy =>
    have e : κ (a • y) = (⟨κ a, h a a.2⟩ : O) • κ y := by
      show κ ((a : K) * y) = κ a * κ y; rw [map_mul]
    rw [e]; exact (Submodule.span O (κ '' S)).smul_mem _ hy

theorem spanIn_subset_spanIn_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  unfold spanIn at *
  rw [SetLike.coe_subset_coe, Submodule.span_le]
  exact h

theorem isVal_comap (κ : K →ₐ[k] K') {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) : IsValuationSubalgebra (O.comap κ) := by
  intro x
  rcases hO (κ x) with h | h
  · exact Or.inl h
  · exact Or.inr (show κ x⁻¹ ∈ O by rw [map_inv₀]; exact h)

theorem apply_mem_of_mem_normalize (κ : K →ₐ[k] K') {S : Subalgebra k K} {R : Subalgebra k K'} (hR : IsNormal R)
    (hS : ∀ x ∈ S, κ x ∈ R) : ∀ x ∈ GlobalPresentations.normalization S, κ x ∈ R := by
  have : GlobalPresentations.normalization S ≤ R.comap κ := by
    unfold GlobalPresentations.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    let φ : S →+* R :=
      { toFun := fun s => ⟨κ (s : K), hS s s.2⟩
        map_one' := Subtype.ext (map_one κ)
        map_mul' := fun a b => Subtype.ext (map_mul κ (a : K) b)
        map_zero' := Subtype.ext (map_zero κ)
        map_add' := fun a b => Subtype.ext (map_add κ (a : K) b) }
    have hi : IsIntegral R (κ.toRingHom x) :=
      IsIntegral.map_of_comp_eq φ κ.toRingHom (by ext s; rfl) hx
    exact hR _ hi
  exact fun x hx => this hx

theorem map_mem_of_mem_spec_of_isUnitIn (hB : SubalgebraSpecProperties k) (κ : K →ₐ[k] K') {B y : Subalgebra k K} {R : Subalgebra k K'} (hy : y ∈ spec B)
    (hBR : ∀ x ∈ B, κ x ∈ R) (hU : ∀ b ∈ B, IsUnitIn y b → IsUnitIn R (κ b)) : ∀ x ∈ y, κ x ∈ R := by
  intro x hx
  obtain ⟨-, -, hl⟩ := hB.spec_iff.1 hy
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hl x hx
  rw [map_div₀, div_eq_mul_inv]
  exact R.mul_mem (hBR a ha) (hU b hb hu).2.2
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end SpanInImage

section SpanInMonomialIdealSum

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mul_mem_spanIn_image_mul {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ spanIn R T) (c : K) :
    x * c ∈ spanIn R ((fun t => t * c) '' T) := by
  have hx' : x ∈ Submodule.span R T := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [zero_mul]; exact (Submodule.span R _).zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact (Submodule.span R _).add_mem hx hy
  | smul a y _ hy =>
    have e : a • y * c = a • (y * c) := by
      show (a : K) * y * c = (a : K) * (y * c)
      ring
    rw [e]
    exact (Submodule.span R _).smul_mem _ hy

theorem mem_spanIn_of_mem {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ T) : x ∈ spanIn R T :=
  Submodule.subset_span hx

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {T : Set K} :
    spanIn R T ⊆ spanIn S T := by
  rw [← spanIn_spanIn_of_le h T]
  exact Submodule.subset_span
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem map_mem_spanIn_monomialIdealSum {A₀ Ac A₁ : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    {i₁ : A₀.K →ₐ[k] A₁.K} (κ : Ac.K →ₐ[k] A₁.K) (u : ι → A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = u b) (S : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf k A₀.K)
    {RX : Subalgebra k A₀.K} {Rc : Subalgebra k Ac.K} {R₁ R : Subalgebra k A₁.K} (hR₁R : R₁ ≤ R)
    (hRcR : ∀ x ∈ Rc, κ x ∈ R)
    (hpc : ∀ d, pullbackIdeal ic A₀.space (J d) Rc = spanIn Rc (ic '' J d RX))
    (hp1 : ∀ d, pullbackIdeal i₁ A₀.space (J d) R₁ = spanIn R₁ (i₁ '' J d RX)) :
    ∀ x ∈ monomialIdealSum A₀ Ac ic μ S J Rc, κ x ∈ spanIn R (monomialIdealSum A₀ A₁ i₁ u S J R₁) := by
  intro x hx
  have h1 := map_mem_spanIn_image κ hRcR x hx
  refine spanIn_subset_spanIn_of_subset_spanIn ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy
  obtain ⟨d, hd, g, hg, rfl⟩ := hy
  rw [hpc d] at hg
  have h2 := map_mem_spanIn_image κ hRcR g hg
  have e : κ (g * ∏ b, μ b ^ d b) = κ g * ∏ b, u b ^ d b := by
    rw [map_mul, map_prod]
    simp [map_pow, hκ2]
  rw [e]
  have h3 := mul_mem_spanIn_image_mul h2 (∏ b, u b ^ d b)
  refine spanIn_subset_spanIn_of_subset_spanIn ?_ h3
  rintro _ ⟨_, ⟨_, ⟨g', hg', rfl⟩, rfl⟩, rfl⟩
  refine spanIn_subset_spanIn_of_le hR₁R (mem_spanIn_of_mem ?_)
  show _ ∈ spanIn R₁ _
  refine mem_spanIn_of_mem ?_
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  refine ⟨d, hd, i₁ g', ?_, by rw [hκ1]⟩
  rw [hp1 d]
  exact mem_spanIn_of_mem ⟨g', hg', rfl⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end SpanInMonomialIdealSum

section IntegralClosureIdealSeminorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_spanIn_singleton_of_mem_integralClosureIdeal (hL : CommutativeAlgebraHypotheses k) (κ : K →ₐ[k] K') {Rc : Subalgebra k K} {R : Subalgebra k K'} (hRn : IsNormal R)
    (hRcR : ∀ x ∈ Rc, κ x ∈ R) {I : Set K} {h : K'} (hI : ∀ x ∈ I, κ x ∈ spanIn R {h}) :
    ∀ F ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Rc I, κ F ∈ spanIn R {h} := by
  intro F hF
  rw [← hL.icl.princ hRn, hL.icl.val]
  intro O hO hRO
  have hRcO : Rc ≤ O.comap κ := fun x hx => hRO (hRcR x hx)
  have h1 := (hL.icl.val.1 hF) (O.comap κ) (isVal_comap κ hO) hRcO
  have h2 := map_mem_spanIn_image κ (O' := O.comap κ) (O := O) (fun x hx => hx) F h1
  refine spanIn_subset_spanIn_of_subset_spanIn ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact spanIn_subset_spanIn_of_le hRO (hI x hx)

theorem toFun_mul (w : GlobalPresentations.SeminormPoint k K) {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x * y) = w.v x * w.v y :=
  w.mul x hx y hy

theorem toFun_le_mul_of_mem_mulIdeal_principalIdeal {ζ : GlobalPresentations.SeminormPoint k K} {Rc y : Subalgebra k K} {Ξ₁ : IdealSheaf k K} {j m : K} (hcRc : ζ.HasCenterOn Rc)
    (hcy : ζ.HasCenterOn y) (hj : j ∈ Rc) (hj0 : j ≠ 0) (hm : m ∈ Rc) (hΞ : Ξ₁ Rc ⊆ Rc)
    (hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y) :
    ∀ x ∈ mulIdeal Ξ₁ (principalIdeal m) Rc, x ∈ Rc ∧ ζ.v x ≤ ζ.v j * ζ.v m := by
  refine mem_and_toFun_le_of_mem_spanIn ζ hcRc ?_ (mul_nonneg (ζ.nonneg _) (ζ.nonneg _)) ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hb
    exact Rc.mul_mem (hΞ ha) (Rc.mul_mem hr hm)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hb
    have hR := hcRc.1
    have hay : a / j ∈ ζ.R := hcy.1 (hyj a ha)
    have e : a = a / j * j := by field_simp
    have hva : ζ.v a ≤ ζ.v j := by
      rw [e, toFun_mul ζ hay (hR hj)]
      exact mul_le_of_le_one_left (ζ.nonneg _) ((hcy.2 _ (hyj a ha)).1)
    rw [toFun_mul ζ (hR (hΞ ha)) (hR (Rc.mul_mem hr hm)), toFun_mul ζ (hR hr) (hR hm)]
    have hvr : ζ.v r ≤ 1 := (hcRc.2 r hr).1
    calc ζ.v a * (ζ.v r * ζ.v m) ≤ ζ.v j * (1 * ζ.v m) := by
          apply mul_le_mul hva (mul_le_mul_of_nonneg_right hvr (ζ.nonneg _))
            (mul_nonneg (ζ.nonneg _) (ζ.nonneg _)) (ζ.nonneg _)
      _ = ζ.v j * ζ.v m := by ring

theorem toFun_le_mul_of_mem_integralClosureIdeal (hL : CommutativeAlgebraHypotheses k) {ζ : GlobalPresentations.SeminormPoint k K} {Rc y : Subalgebra k K} {Ξ₁ : IdealSheaf k K} {j m : K}
    (hRcn : IsNormal Rc) (hcRc : ζ.HasCenterOn Rc) (hcy : ζ.HasCenterOn y) (hj : j ∈ Rc) (hj0 : j ≠ 0) (hm : m ∈ Rc)
    (hΞ : Ξ₁ Rc ⊆ Rc) (hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y) :
    ∀ F ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Rc (mulIdeal Ξ₁ (principalIdeal m) Rc), F ∈ Rc ∧ ζ.v F ≤ ζ.v j * ζ.v m := by
  intro F hF
  have hb := toFun_le_mul_of_mem_mulIdeal_principalIdeal hcRc hcy hj hj0 hm hΞ hyj
  have hsub : mulIdeal Ξ₁ (principalIdeal m) Rc ⊆ Rc := fun x hx => (hb x hx).1
  have hFR : F ∈ Rc := (hL.icl.sub hRcn hsub hF).1
  exact ⟨hFR, hL.icl.norm hcRc (fun x hx => hcRc.1 (hsub hx)) (hcRc.1 hFR) hF
    (mul_nonneg (ζ.nonneg _) (ζ.nonneg _)) (fun x hx => (hb x hx).2)⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end IntegralClosureIdealSeminorm

section CubeChartOfGenerator

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨s, -, -, hch, rfl⟩ := hW.1
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hch A hA, hRA, Set.subset_biUnion_of_mem hA⟩

theorem toFun_prod_pow_pos {K : Type u} [Field K] [Algebra k K] (w : GlobalPresentations.SeminormPoint k K) {ι : Type} [Fintype ι] (x : ι → K)
    (hx : ∀ b, x b ∈ w.R) (hp : ∀ b, 0 < w.v (x b)) (n : ℕ) : 0 < w.v ((∏ b, x b) ^ n) := by
  classical
  have hmem : ∀ s : Finset ι, (∏ b ∈ s, x b) ∈ w.R := fun s => w.R.prod_mem fun b _ => hx b
  have hpos : ∀ s : Finset ι, 0 < w.v (∏ b ∈ s, x b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, w.one]; exact one_pos
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, w.mul _ (hx a) _ (hmem s)]
      exact mul_pos (hp a) ih
  induction n with
  | zero => rw [pow_zero, w.one]; exact one_pos
  | succ n ih =>
    rw [pow_succ, w.mul _ (w.R.pow_mem (hmem _) n) _ (hmem _)]
    exact mul_pos ih (hpos _)

theorem toFun_pos_of_div_mem_of_mem_tube (hL : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {Ξ₁ : IdealSheaf k A.K} (hΞ : A.F.IsAdmissibleIdeal A.space Ξ₁) {ζ : A.Point} (hζ : ζ ∈ A.F.tube A.space)
    {Rc y : Subalgebra k A.K} (hRc : Rc ∈ A.space) (hcRc : ζ.HasCenterOn Rc) (hcy : ζ.HasCenterOn y) {j : A.K} (hj : j ∈ Rc)
    (hj0 : j ≠ 0) (hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y) : 0 < ζ.v j := by
  have hpos : 0 < idealNorm A.space Ξ₁ ζ :=
    hL.model.pos (hL.model.self A.F).1 (isOpenIn_self A.F.var) hΞ.1 hΞ.2.2 hζ
  obtain ⟨hsub, -, T, hT, hTne, heq⟩ := hL.idls.at_pt (isOpenIn_self A.F.var) hΞ.1 hRc
  have hTs : T ⊆ Rc := fun x hx => hsub (by rw [heq]; exact Submodule.subset_span hx)
  have hTne' : T.Nonempty := let ⟨f, hf, _⟩ := hTne; ⟨f, hf⟩
  obtain ⟨⟨g, hg, hng⟩, -⟩ := hL.valuation_point.norm A.F.var hRc hcRc hT hTne' hTs heq
  have hgΞ : g ∈ Ξ₁ Rc := by rw [heq]; exact Submodule.subset_span hg
  have hR := hcRc.1
  have hay : g / j ∈ ζ.R := hcy.1 (hyj g hgΞ)
  have e : g = g / j * j := by field_simp
  have hvg : ζ.v g ≤ ζ.v j := by
    rw [e, ζ.mul _ hay _ (hR hj)]
    exact mul_le_of_le_one_left (ζ.nonneg _) ((hcy.2 _ (hyj g hgΞ)).1)
  rw [← hng] at hvg
  linarith

theorem map_mem_of_mem_spec_cubeChartOfGenerator (hB : SubalgebraSpecProperties k) {A₀ Ac A₁ : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    {i₁ : A₀.K →ₐ[k] A₁.K} (κ : Ac.K →ₐ[k] A₁.K) (u : ι → A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = u b) {ζ : Ac.Point} {η₁ : A₁.Point} (hrk : IsRestriction κ η₁ ζ) {RX : Subalgebra k A₀.K}
    {px : A₀.K} {Rc : Subalgebra k Ac.K} {R₁ R : Subalgebra k A₁.K} (hR₁R : R₁ ≤ R) (hRn : IsNormal R)
    (hcR : η₁.HasCenterOn R) (hcRc : ζ.HasCenterOn Rc)
    (hspec : Rc ∈ spec (cubeChartOfGenerator ic RX px μ (fun _ => 1))) (hRX : ∀ x ∈ RX, i₁ x ∈ R₁)
    (hu : ∀ b, u b ∈ R₁ ∧ i₁ px / u b ∈ R₁) : ∀ x ∈ Rc, κ x ∈ R := by
  have hgen : ∀ x ∈ Algebra.adjoin k ((RX.map ic : Set Ac.K) ∪ Set.range μ ∪
      Set.range (fun a => ic px ^ (fun _ => 1) a / μ a)), κ x ∈ R := by
    have : Algebra.adjoin k ((RX.map ic : Set Ac.K) ∪ Set.range μ ∪
        Set.range (fun a => ic px ^ (fun _ => 1) a / μ a)) ≤ R.comap κ := by
      rw [Algebra.adjoin_le_iff]
      rintro x ((⟨y, hy, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩)
      · show κ (ic y) ∈ R; rw [hκ1]; exact hR₁R (hRX y hy)
      · show κ (μ b) ∈ R; rw [hκ2]; exact hR₁R (hu b).1
      · show κ (ic px ^ 1 / μ b) ∈ R
        rw [pow_one, map_div₀, hκ1, hκ2]; exact hR₁R (hu b).2
    exact fun x hx => this hx
  refine map_mem_of_mem_spec_of_isUnitIn hB κ hspec (apply_mem_of_mem_normalize κ hRn hgen) (fun b hb hub => ?_)
  have hbR := apply_mem_of_mem_normalize κ hRn hgen b hb
  refine isUnitIn_of_toFun_eq_one hcR hbR ?_
  rw [← hrk.2 b]
  exact toFun_eq_one_of_isUnitIn hcRc hub
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end CubeChartOfGenerator

section PrincipalCenterOnModel

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem le_normalization {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A :=
  fun a ha => Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := K) (x := ⟨a, ha⟩))

theorem isPoint_of_mem (hL : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hL.var.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem map_mem_of_isCenterOnModel_of_isPrincipalAt (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k)
    {A₀ Ac A₁ : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    (hcc : IsCube A₀ Ac ic μ (fun _ => 1)) {i₁ : A₀.K →ₐ[k] A₁.K} {υ : Type} [Fintype υ] {w : υ → A₁.K}
    (hc1 : IsCube A₀ A₁ i₁ w (fun _ => 1)) (κ : Ac.K →ₐ[k] A₁.K) (u : ι → A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = u b) (hu : ∀ b, ∃ a, u b = w a)
    {η : A₀.Point} {ζ : Ac.Point} {η₁ : A₁.Point} (hrc : IsRestriction ic ζ η) (hr1 : IsRestriction i₁ η₁ η) (hrk : IsRestriction κ η₁ ζ)
    (hη : η ∈ A₀.F.tube A₀.space) (hζ : ζ ∈ Ac.F.tube Ac.space) (hμpos : ∀ b, 0 < ζ.v (μ b))
    {s : IdealSheaf k A₁.K} {R : Subalgebra k A₁.K} (hR : IsCenterOnBlowup A₁.F s η₁ R) (hRn : IsNormal R)
    {Ξ₁ : IdealSheaf k Ac.K} (hΞ : Ac.F.IsAdmissibleIdeal Ac.space Ξ₁) {y : Subalgebra k Ac.K} (hy : IsCenterOnBlowup Ac.F Ξ₁ ζ y)
    (S : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf k A₀.K) (n : ℕ)
    (hhom : ∀ R ∈ Ac.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (monomialIdealSum A₀ Ac ic μ S J R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R))
    (hP : IsPrincipalAt (pullback A₁.space (monomialIdealSum A₀ A₁ i₁ u S J)) R) :
    ∀ f ∈ y, κ f ∈ R := by
  obtain ⟨R₁, RX, px, hR₁, hdR, hc₁, hRX, hcX, -, -, hπ, -, hRXR₁, hw, hlocR⟩ := exists_dominated_boundaryIdeal_of_isCenterOnModel hL hQ hc1 hr1 hη hR
  have hu' : ∀ b, u b ∈ R₁ ∧ i₁ px / u b ∈ R₁ := by
    intro b
    obtain ⟨a, ha⟩ := hu b
    obtain ⟨h1, -, h3⟩ := hw a
    rw [ha]; exact ⟨h1, by simpa using h3⟩
  obtain ⟨Rc, hRc, j, hj, hj0, B, hB, hyspec, hdy⟩ := hy.1
  subst hB
  have hcRc : ζ.HasCenterOn Rc := hasCenter_of_dominates hy.2 hdy
  have hRcm : Rc ∈ monomialCube ic A₀.F.X A₀.F.π μ (fun _ => 1) := by rw [← hcc.X_eq]; exact hRc
  obtain ⟨R₀, hR₀, -, hsp, -, -, hdom, hpull, hg, -⟩ :=
    hQ ic ι μ (fun _ => 1) A₀.F.X A₀.F.π (isCubeVariables_of_isCube hcc) A₀.F.var A₀.F.idl A₀.pp Rc hRcm
  have hc₀ : η.HasCenterOn R₀ := hasCenter_of_dominates (hasCenter_comap ic hrc hcRc) hdom
  have e : R₀ = RX := hL.valuation_point.cen_uniq A₀.F.var hR₀ hRX hc₀ hcX
  rw [e] at hsp hpull hg
  have hspec : Rc ∈ spec (cubeChartOfGenerator ic RX px μ (fun _ => 1)) := by rw [← (hg px hπ).1]; exact hsp
  have hμRc : ∀ b, μ b ∈ Rc := fun b => ((hg px hπ).2 b).1
  have hRcR := map_mem_of_mem_spec_cubeChartOfGenerator hL.base κ u hκ1 hκ2 hrk hdR.1 hRn hR.2 hcRc hspec hRXR₁ hu'
  obtain ⟨R₃, hR₃, -, -, hc₃, hpull1, -⟩ := exists_hasCenter_under_of_isCube hL hQ hc1 hr1 hR₁ hc₁
  have e3 : R₃ = RX := hL.valuation_point.cen_uniq A₀.F.var hR₃ hRX hc₃ hcX
  rw [e3] at hpull1
  have hpc : ∀ d, pullbackIdeal ic A₀.space (J d) Rc = spanIn Rc (ic '' J d RX) := fun d => hpull (J d)
  have hp1 : ∀ d, pullbackIdeal i₁ A₀.space (J d) R₁ = spanIn R₁ (i₁ '' J d RX) := fun d => hpull1 (J d)
  obtain ⟨h, hh⟩ := hP
  have hpullR : pullback A₁.space (monomialIdealSum A₀ A₁ i₁ u S J) R = spanIn R (monomialIdealSum A₀ A₁ i₁ u S J R₁) :=
    hL.idls.pull_at A₁.F.var hR₁ hlocR hdR
  have hk := map_mem_spanIn_monomialIdealSum κ u hκ1 hκ2 S J hdR.1 hRcR hpc hp1
  have hk' : ∀ x ∈ monomialIdealSum A₀ Ac ic μ S J Rc, κ x ∈ spanIn R {h} := fun x hx => by
    rw [← hh, hpullR]; exact hk x hx
  have hRcn : IsNormal Rc := (hL.base.pt (isPoint_of_mem hL Ac.F.var hRc)).2.1
  have hicl := map_mem_spanIn_singleton_of_mem_integralClosureIdeal hL κ hRn hRcR hk'
  set m : Ac.K := (∏ b, μ b) ^ n with hmdef
  have hmRc : m ∈ Rc := Rc.pow_mem (Rc.prod_mem fun b _ => hμRc b) n
  have hΞsub : Ξ₁ Rc ⊆ Rc := (hL.idls.at_pt (isOpenIn_self Ac.F.var) hΞ.1 hRc).1
  have hmem : ∀ a ∈ Ξ₁ Rc, a * m ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Rc (monomialIdealSum A₀ Ac ic μ S J Rc) := by
    intro a ha
    rw [hhom Rc hRc]
    apply hL.icl.span.2.2.1
    exact Submodule.subset_span (Submodule.subset_span
      ⟨a, ha, m, mem_spanIn_singleton.2 ⟨1, Rc.one_mem, by simp⟩, rfl⟩)
  have hrep : ∀ a ∈ Ξ₁ Rc, ∃ r ∈ R, κ (a * m) = r * h := fun a ha =>
    mem_spanIn_singleton.1 (hicl _ (hmem a ha))
  have hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y := fun a ha =>
    le_of_mem_spec hyspec (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)))
  have hjRc : j ∈ Rc := hΞsub hj
  have hbd := toFun_le_mul_of_mem_integralClosureIdeal hL hRcn hcRc hy.2 hjRc hj0 hmRc hΞsub hyj
  set t := ζ.v j * ζ.v m with htdef
  have ht0 : 0 ≤ t := mul_nonneg (ζ.nonneg _) (ζ.nonneg _)
  have bnd : ∀ T : Set A₁.K, (∀ x ∈ T, x ∈ R ∧ η₁.v x ≤ t) → ∀ x ∈ spanIn R T, x ∈ R ∧ η₁.v x ≤ t :=
    fun T hT => mem_and_toFun_le_of_mem_spanIn η₁ hR.2 (fun x hx => (hT x hx).1) ht0 (fun x hx => (hT x hx).2)
  have hgens : ∀ d ∈ S, ∀ g' ∈ J d RX, i₁ g' * ∏ b, u b ^ d b ∈ R ∧ η₁.v (i₁ g' * ∏ b, u b ^ d b) ≤ t := by
    intro d hd g' hg'
    have ex : i₁ g' * ∏ b, u b ^ d b = κ (ic g' * ∏ b, μ b ^ d b) := by
      rw [map_mul, map_prod, hκ1]; simp [map_pow, hκ2]
    have hx : ic g' * ∏ b, μ b ^ d b ∈ monomialIdealSum A₀ Ac ic μ S J Rc := by
      show _ ∈ spanIn Rc _
      refine Submodule.subset_span ?_
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      exact ⟨d, hd, ic g', by rw [hpc d]; exact Submodule.subset_span ⟨g', hg', rfl⟩, rfl⟩
    have hx' : ic g' * ∏ b, μ b ^ d b ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Rc (mulIdeal Ξ₁ (principalIdeal m) Rc) := by
      rw [← hhom Rc hRc]; exact hL.icl.span.2.2.1 (Submodule.subset_span hx)
    obtain ⟨hxR, hxv⟩ := hbd _ hx'
    rw [ex, ← hrk.2]
    exact ⟨hRcR _ hxR, hxv⟩
  have hhR : h ∈ R ∧ η₁.v h ≤ t := by
    have hh' : h ∈ spanIn R (monomialIdealSum A₀ A₁ i₁ u S J R₁) := by
      rw [← hpullR, hh]; exact Submodule.subset_span rfl
    refine bnd _ (fun z hz => ?_) h hh'
    have hz' : z ∈ spanIn R (⋃ d ∈ S, (fun g => g * ∏ b, u b ^ d b) '' pullbackIdeal i₁ A₀.space (J d) R₁) :=
      spanIn_subset_spanIn_of_le hdR.1 hz
    refine bnd _ (fun x hx => ?_) z hz'
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hx
    obtain ⟨d, hd, g, hg, rfl⟩ := hx
    rw [hp1 d] at hg
    have hg2 := mul_mem_spanIn_image_mul (spanIn_subset_spanIn_of_le hdR.1 hg) (∏ b, u b ^ d b)
    refine bnd _ (fun x hx => ?_) _ hg2
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := hx
    exact hgens d hd g' hg'
  obtain ⟨rj, hrj, hrjh⟩ := hrep j hj
  have hmpos : 0 < ζ.v m := toFun_prod_pow_pos ζ μ (fun b => hcRc.1 (hμRc b)) hμpos n
  have hjpos : 0 < ζ.v j := toFun_pos_of_div_mem_of_mem_tube hL Ac hΞ hζ hRc hcRc hy.2 hjRc hj0 hyj
  have htpos : 0 < t := mul_pos hjpos hmpos
  have ht_eq : t = η₁.v rj * η₁.v h := by
    rw [htdef, ← ζ.mul _ (hcRc.1 hjRc) _ (hcRc.1 hmRc), hrk.2, hrjh, η₁.mul _ (hR.2.1 hrj) _ (hR.2.1 hhR.1)]
  have hrj1le : η₁.v rj ≤ 1 := (hR.2.2 rj hrj).1
  have hrj1 : η₁.v rj = 1 := by
    have hh0 : 0 ≤ η₁.v h := η₁.nonneg _
    by_contra hne
    have hlt : η₁.v rj < 1 := lt_of_le_of_ne hrj1le hne
    have : η₁.v rj * η₁.v h < t := by
      calc η₁.v rj * η₁.v h ≤ η₁.v rj * t := mul_le_mul_of_nonneg_left hhR.2 (η₁.nonneg _)
        _ < 1 * t := mul_lt_mul_of_pos_right hlt htpos
        _ = t := one_mul t
    linarith
  have hunit := isUnitIn_of_toFun_eq_one hR.2 hrj hrj1
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [toFun_zero, mul_zero] at ht_eq
    linarith
  have hm0 : m ≠ 0 := fun h0 => by rw [h0, toFun_zero] at hmpos; exact lt_irrefl _ hmpos
  have hkj : ∀ a ∈ Ξ₁ Rc, κ (a / j) ∈ R := by
    intro a ha
    obtain ⟨ra, hra, hrah⟩ := hrep a ha
    have e1 : a / j = (a * m) / (j * m) := by field_simp
    have e2 : κ (a / j) = ra * rj⁻¹ := by
      rw [e1, map_div₀, hrah, hrjh]
      field_simp [hh0, hunit.2.1]
    rw [e2]; exact R.mul_mem hra hunit.2.2
  have hgen : ∀ x ∈ Algebra.adjoin k ((Rc : Set Ac.K) ∪ (fun f => f / j) '' Ξ₁ Rc), κ x ∈ R := by
    have : Algebra.adjoin k ((Rc : Set Ac.K) ∪ (fun f => f / j) '' Ξ₁ Rc) ≤ R.comap κ := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨a, ha, rfl⟩)
      · exact hRcR x hx
      · exact hkj a ha
    exact fun x hx => this hx
  refine map_mem_of_mem_spec_of_isUnitIn hL.base κ hyspec (apply_mem_of_mem_normalize κ hRn hgen) (fun b hb hub => ?_)
  have hbR := apply_mem_of_mem_normalize κ hRn hgen b hb
  refine isUnitIn_of_toFun_eq_one hR.2 hbR ?_
  rw [← hrk.2 b]
  exact toFun_eq_one_of_isUnitIn hy.2 hub
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end PrincipalCenterOnModel
