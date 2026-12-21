module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.ValuationSubalgebraComap
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions

@[expose] public section

section MonomialGenerator

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_principalIdeal_prod (hSee : SeeingProperties k) (B : LocalizedFrame k) {ι : Type} (x : ι → B.K) (hx : ∀ a, B.IsStable (principalIdeal (x a)))
    (s : Finset ι) : B.IsStable (principalIdeal (∏ b ∈ s, x b)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, principalIdeal_one]
    exact (hSee.st B).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mulIdeal_principalIdeal]
    exact ((hSee.st B).2.2 _ _ (hx a) ih).1

theorem isStable_principalIdeal_pow (hSee : SeeingProperties k) (B : LocalizedFrame k) (x : B.K) (hx : B.IsStable (principalIdeal x)) (n : ℕ) : B.IsStable (principalIdeal (x ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, principalIdeal_one]
    exact (hSee.st B).1
  | succ n ih =>
    rw [pow_succ, ← mulIdeal_principalIdeal]
    exact ((hSee.st B).2.2 _ _ ih hx).1

theorem pullback_principalIdeal (hL : CommutativeAlgebraHypotheses k) (B : LocalizedFrame k) (c : B.K) {y' R' : Subalgebra k B.K} (hy : BirationalSubalgebras.IsLocalSubalgebra y') (hR' : R' ∈ B.space)
    (hd : Dominates y' R') : pullback B.space (principalIdeal c) y' = spanIn y' {c} := by
  rw [hL.idls.pull_at B.F.var hR' hy hd]
  show ((Submodule.span y' (spanIn R' {c}) : Submodule y' B.K) : Set B.K) = _
  rw [span_spanIn_eq_span_of_le hd.1]
  rfl

theorem exists_monomial_generator_of_isPrincipalAt (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) (B : LocalizedFrame k) (a : IdealSheaf k B.K) (ha : B.IsStable a) {y' R' : Subalgebra k B.K}
    (hy : IsPoint y') (hR' : R' ∈ B.space) (hd : Dominates y' R') (hP : IsPrincipalAt (pullback B.space a) y') :
    ∃ m ∈ monomials B.boundaryIdeal y', ∀ O : Subalgebra k B.K, y' ≤ O →
      Submodule.span O (a R') = Submodule.span O {m} := by
  obtain ⟨hyL, hyN, -⟩ := hL.base.pt hy
  have hQ : B.F.IsAdmissibleIdeal B.space a := ha.1
  obtain ⟨g, hg⟩ := hP
  rw [hL.idls.pull_at B.F.var hR' hyL hd] at hg
  obtain ⟨R'', hR'', hdR''⟩ := hL.normalizedBlowup.up B.F.var hQ.1 hR' hyL hyN hd ⟨g, hg⟩
  have hPr'' : IsPrincipalAt (pullback B.space a) R'' := (hL.normalizedBlowup.var B.F.var hQ.1).2.2.1 R'' hR''
  obtain ⟨m, hm, hma, -⟩ := hC.cn.pr_mono (F := B.F) hQ hQ hR'' hPr''
  obtain ⟨R₂, hR₂, j₀, hj₀, hj₀0, A₂, hA₂, hsp, hd₂⟩ := hR''
  have hR''L : BirationalSubalgebras.IsLocalSubalgebra R'' := (hL.base.spec_iff.1 hsp).1
  have e : R₂ = R' := hL.var.dom_eq B.F.var hR₂ hR' hyL (dominates_trans hdR'' hd₂) hd
  subst e
  rw [hL.idls.pull_at B.F.var hR₂ hR''L hd₂] at hma
  have hmy : m ∈ monomials B.boundaryIdeal y' := by
    refine ⟨hdR''.1 hm.1, hm.2.1, ?_⟩
    show pullback B.space B.F.π y' ⊆ _
    rw [hL.idls.pull_at B.F.var hR₂ hyL hd]
    refine spanIn_subset_radicalIn_singleton (hdR''.1 hm.1) (fun f hf => radicalIn_mono hdR''.1 (hm.2.2 ?_))
    show f ∈ pullback B.space B.F.π R''
    rw [hL.idls.pull_at B.F.var hR₂ hR''L hd₂]
    exact Submodule.subset_span hf
  refine ⟨m, hmy, fun O hO => ?_⟩
  rw [← span_spanIn_eq_span_of_le (hdR''.1.trans hO) (a R₂), hma, span_spanIn_eq_span_of_le (hdR''.1.trans hO)]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages

end MonomialGenerator

section SpanImageComap

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_image_mul_right (O : Subalgebra k K) (X : Set K) (q : K) :
    Submodule.span O ((fun g => g * q) '' X) = Submodule.span O X * Submodule.span O {q} := by
  rw [← span_products_eq_span_mul_span]
  congr 1
  ext f
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, q, rfl, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨a, ha, rfl⟩

theorem span_image_span_comap (h : K →ₐ[k] K') (O : Subalgebra k K') (X : Set K) :
    Submodule.span O (h '' (Submodule.span (O.comap h) X : Set K)) = Submodule.span O (h '' X) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (Submodule.subset_span)))
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_span_image_of_mem_span_comap h O hx

theorem span_image_eq_of_span_comap_eq (h : K →ₐ[k] K') (O : Subalgebra k K') {X Y : Set K}
    (e : Submodule.span (O.comap h) X = Submodule.span (O.comap h) Y) :
    Submodule.span O (h '' X) = Submodule.span O (h '' Y) := by
  rw [← span_image_span_comap h O X, e, span_image_span_comap]
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem span_eq_of_integralClosureIdeal_eq (hL : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {R O : Subalgebra k K}
    {I I' : Set K} (hR : spanIn R I = I) (hR' : spanIn R I' = I') (e : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I') (hO : IsValuationSubalgebra O)
    (hRO : R ≤ O) : Submodule.span O I = Submodule.span O I' := by
  have key : ∀ {X Y : Set K}, spanIn R X = X → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R X = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R Y →
      Submodule.span O X ≤ Submodule.span O Y := by
    intro X Y hX eXY
    rw [Submodule.span_le]
    intro x hx
    have h1 : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R X := (hL.icl.span (R := R) (I := X)).2.2.1 (by rw [hX]; exact hx)
    rw [eXY] at h1
    exact (hL.icl.val.1 h1) O hO hRO
  exact le_antisymm (key hR e) (key hR' e.symm)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages

end SpanImageComap

section HomogeneousMonotone

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem spanIn_idem {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (X : Set K) :
    spanIn R (spanIn R X) = spanIn R X := by
  show ((Submodule.span R (spanIn R X) : Submodule R K) : Set K) = _
  rw [span_spanIn_eq_span_of_le le_rfl]; rfl

theorem span_spanIn_of_le {K : Type u} [Field K] [Algebra k K] {O y : Subalgebra k K} (h : y ≤ O) (X : Set K) :
    Submodule.span O (spanIn y X) = Submodule.span O X := span_spanIn_eq_span_of_le h X
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem homogeneousMonotone_of_orderCalculus (hL : CommutativeAlgebraHypotheses k) (hFL : FamilyProperties k) (hC : OrderCalculus k) (hMC : MonomialsMapToCube k) (hPC : PrincipalPullbackToCube k) :
    IntegralClosureMonomialOnSquare k := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU Ξ₁ S J n z hcube hsq hΞ hJ hhom hz hzR hprin
  have hx : ∀ a, B.IsStable (principalIdeal (jc (μ a))) := fun a => ((hFL.cubeProperties _ _ _ _ _ _ hsq.BU).2.2.2.2.2.1 a).1
  have hPst : B.IsStable (principalIdeal (jc ((∏ b, μ b) ^ n))) := by
    have := isStable_principalIdeal_pow hC.see B _ (isStable_principalIdeal_prod hC.see B _ hx Finset.univ) n
    simpa [map_pow, map_prod] using this
  refine ⟨principalIdeal (jc ((∏ b, μ b) ^ n)), hPst, fun y' hy' ⟨R', hR', hd⟩ => pullback_principalIdeal hL B _ hy' hR' hd, ?_⟩
  rintro y' hy' ⟨R'₀, hR'₀, hd₀⟩ hdz
  have hyL : BirationalSubalgebras.IsLocalSubalgebra y' := (hL.base.pt hy').1
  have hmono : ∀ d ∈ S, ∃ m ∈ monomials B.boundaryIdeal y', ∀ O : Subalgebra k B.K, y' ≤ O →
      Submodule.span O (pullbackIdeal (jc.comp ic) A₀.space (J d) R'₀) = Submodule.span O {m} := fun d hd =>
    exists_monomial_generator_of_isPrincipalAt hL hC B _ ((hFL.cubeProperties _ _ _ _ _ _ hsq.B0).2.2.2.1 _ (hJ d)) hy' hR'₀ hd₀
      (hPC A₀ Ac AU B ι υ ic μ iU u N jc jU hsq (J d) (hJ d) z y' hz hzR hy' ⟨R'₀, hR'₀, hd₀⟩ hdz (hprin d hd))
  choose! m hm hmO using hmono
  have hmu : ∀ b, jc (μ b) ∈ monomials B.boundaryIdeal y' :=
    (hMC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU y' hyL ⟨R'₀, hR'₀, hd₀⟩).1
  refine ⟨⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}, ?_, ?_⟩
  · intro x hx'
    simp only [Set.mem_iUnion, Set.image_singleton, Set.mem_singleton_iff] at hx'
    obtain ⟨d, hd, rfl⟩ := hx'
    exact mul_prod_pow_mem_monomials _ d hmu Finset.univ _ (hm d hd)
  ext f
  rw [hL.icl.val_dom hyL, hL.icl.val_dom hyL]
  refine forall_congr' fun O => imp_congr_right fun hO => imp_congr_right fun hOy => ?_
  suffices key : Submodule.span O (pullback B.space (mulIdeal (pullbackIdeal jc Ac.space Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) by
    simp only [spanIn]; rw [key]
  have hR'X : R'₀ ∈ monomialCube jc Ac.F.X Ac.F.π (fun a => jU (u a)) N := hsq.Bc.X_eq ▸ hR'₀
  obtain ⟨R₀, hR₀, hdR₀, -⟩ := hR'X
  have hR₀X : R₀ ∈ monomialCube ic A₀.F.X A₀.F.π μ (fun _ => 1) := hcube.X_eq ▸ hR₀
  obtain ⟨R₀s, hR₀s, hdR₀s, -⟩ := hR₀X
  have hR'X0 : R'₀ ∈ monomialCube (jc.comp ic) A₀.F.X A₀.F.π (Sum.elim (fun b => jc (μ b)) fun a => jU (u a))
      (Sum.elim (fun _ => 1) N) := hsq.B0.X_eq ▸ hR'₀
  obtain ⟨R₁, hR₁, hdR₁, -⟩ := hR'X0
  have hOR' : Dominates O R'₀ := dominates_trans hOy hd₀
  have hOc : Dominates (O.comap jc) R₀ := dominates_comap_of_dominates_map jc (dominates_trans hOR' hdR₀)
  have hOcc : Dominates ((O.comap jc).comap ic) R₀s := dominates_comap_of_dominates_map ic (dominates_trans hOc hdR₀s)
  have hOval : IsValuationSubalgebra (O.comap jc) := isValuationSubalgebra_comap jc hO
  have e₁ : R₁ = R₀s := A₀.F.var.2 R₁ hR₁ R₀s hR₀s (O.comap (jc.comp ic)) (isValuationSubalgebra_comap _ hO)
    (dominates_comap_of_dominates_map _ (dominates_trans hOR' hdR₁)) (by rw [← comap_comap]; exact hOcc)
  have hL1 : Submodule.span O (pullback B.space (mulIdeal (pullbackIdeal jc Ac.space Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (spanIn y' _) = _
    rw [span_spanIn_of_le hOy.1, setOf_dominated_eq B.F.var _ hR'₀ hO hOy hd₀]
    show Submodule.span O (spanIn R'₀ _) = _
    rw [span_spanIn_eq_span_of_le hOR'.1, span_products_eq_span_mul_span]
    congr 1
    · show Submodule.span O (spanIn R'₀ _) = _
      rw [span_spanIn_eq_span_of_le hOR'.1, setOf_dominated_map_eq_image Ac.F.var jc Ξ₁ hR₀ hO hOR' hdR₀]
    · show Submodule.span O (spanIn R'₀ _) = _
      rw [span_spanIn_eq_span_of_le hOR'.1]
  have hH : Submodule.span O (jc '' monomialIdealSum A₀ Ac ic μ S J R₀) =
      Submodule.span O (jc '' mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) :=
    span_image_eq_of_span_comap_eq jc O (span_eq_of_integralClosureIdeal_eq hL (spanIn_idem _ _) (spanIn_idem _ _) (hhom R₀ hR₀) hOval hOc.1)
  have hM : Submodule.span O (jc '' mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (jc '' spanIn R₀ _) = _
    rw [span_image_spanIn_of_le_comap jc O hOc.1, image_products_eq_products_image, span_products_eq_span_mul_span]
    congr 1
    show Submodule.span O (jc '' spanIn R₀ _) = _
    rw [span_image_spanIn_of_le_comap jc O hOc.1, Set.image_singleton]
  have hHom : Submodule.span O (jc '' monomialIdealSum A₀ Ac ic μ S J R₀) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    show Submodule.span O (jc '' spanIn R₀ _) = _
    rw [span_image_spanIn_of_le_comap jc O hOc.1, Set.image_iUnion₂, Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [Set.image_image]
    have e2 : (fun g => jc (g * ∏ b, μ b ^ d b)) = (fun g => g * ∏ b, jc (μ b) ^ d b) ∘ jc := by
      funext g; simp [map_prod, map_pow]
    rw [e2, Set.image_comp, span_image_mul_right, ← hmO d hd O hOy.1]
    congr 1
    show Submodule.span O (jc '' spanIn R₀ _) = Submodule.span O (spanIn R'₀ _)
    rw [span_image_spanIn_of_le_comap jc O hOc.1, setOf_dominated_map_eq_image A₀.F.var ic (J d) hR₀s hOval hOc hdR₀s, Set.image_image,
      span_spanIn_eq_span_of_le hOR'.1, setOf_dominated_map_eq_image A₀.F.var (jc.comp ic) (J d) hR₁ hO hOR' hdR₁, e₁]
    rfl
  have hT : Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    rw [Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [span_image_mul_right]
  rw [hL1, ← hM, ← hH, hHom, hT]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end HomogeneousMonotone
