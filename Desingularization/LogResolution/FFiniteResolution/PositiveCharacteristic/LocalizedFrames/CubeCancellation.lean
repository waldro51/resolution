module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeChart
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DominatesMapComap

@[expose] public section

section GradedSpanDivision

section CubeChartComp

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {A B C : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K} {N' : ι' → ℕ}

theorem adjoin_chartGenerators_comp_le (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) {R : Subalgebra k A.K} {g : A.K}
    (hg : A.F.π R = spanIn R {g}) {R' : Subalgebra k B.K} (hd : Dominates R' (R.map i))
    (hDB : cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))) ≤ R') (hπ : B.F.π R' = spanIn R' {i g}) :
    Algebra.adjoin k (chartGenerators (h.comp i) R A.F.π v' N') ≤
      Algebra.adjoin k (chartGenerators h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) := by
  apply adjoin_chartGenerators_le
  · intro x hx
    show h (i x) ∈ _
    exact map_mem_adjoin_chartGenerators (map_mem_of_dominates hd x hx)
  · intro a'
    obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a =>
      rw [← hv a]
      exact map_mem_adjoin_chartGenerators (hDB (adjoin_chartGenerators_le_cubeChart (v_mem_adjoin_chartGenerators a)))
    | inr b => exact v_mem_adjoin_chartGenerators (v := fun b => v' (e (Sum.inr b))) b
  · intro a' f hf
    obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a =>
      rw [← hv a, AlgHom.comp_apply, ← map_div₀]
      exact map_mem_adjoin_chartGenerators (hDB (adjoin_chartGenerators_le_cubeChart (div_mem_adjoin_chartGenerators (N := fun a => N' (e (Sum.inl a))) a hf)))
    | inr b =>
      rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hg] at hf
      have h1 : i f ∈ powIdeal B.F.π (N' (e (Sum.inr b))) R' := by
        rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hπ]
        have hs := map_mem_spanIn_image (R' := R') (map_mem_of_dominates hd) hf
        rwa [Set.image_singleton, map_pow] at hs
      exact div_mem_adjoin_chartGenerators (v := fun b => v' (e (Sum.inr b))) (N := fun b => N' (e (Sum.inr b))) b h1

theorem cubeChart_le_of_cubeChart_comp_le (L : CommutativeAlgebraHypotheses k) {R : Subalgebra k A.K} {g : A.K} (hg : A.F.π R = spanIn R {g})
    {R' : Subalgebra k B.K} (hπ : B.F.π R' = spanIn R' {i g}) {T : Subalgebra k C.K} (hT : IsNormal T)
    (hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ T) (hChartMapMem : ∀ y ∈ R', h y ∈ T) :
    cubeChart h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b))) ≤ T := by
  refine NormalizedBlowupProperties.normalization_le L.base (adjoin_chartGenerators_le hChartMapMem ?_ ?_) hT
  · intro b
    exact hDC (adjoin_chartGenerators_le_cubeChart (v_mem_adjoin_chartGenerators (e (Sum.inr b))))
  · intro b f hf
    rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hπ] at hf
    have h1 := map_mem_spanIn_image (R' := T) hChartMapMem hf
    rw [Set.image_singleton, map_pow] at h1
    rw [div_eq_mul_inv]
    refine NormalizedBlowupProperties.mul_mem_of_mem_spanIn le_rfl ?_ h1
    rintro x rfl
    have hm : g ^ N' (e (Sum.inr b)) ∈ powIdeal A.F.π (N' (e (Sum.inr b))) R := by
      rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hg]
      exact Submodule.subset_span rfl
    have hx := hDC (adjoin_chartGenerators_le_cubeChart (div_mem_adjoin_chartGenerators (i := h.comp i) (e (Sum.inr b)) hm))
    rw [← div_eq_mul_inv]
    simpa [map_pow] using hx

theorem map_mem_cubeChart_comp (L : CommutativeAlgebraHypotheses k) (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) (R : Subalgebra k A.K) :
    ∀ x ∈ cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))), h x ∈ cubeChart (h.comp i) R A.F.π v' N' := by
  intro x hx
  unfold cubeChart at *
  rw [mem_normalization, L.base.normal_val] at hx ⊢
  intro O hO hXO
  refine hx (O.comap h) (isValuationSubalgebra_comap hO) (adjoin_chartGenerators_le ?_ ?_ ?_)
  · intro y hy
    exact hXO (map_mem_adjoin_chartGenerators (i := h.comp i) hy)
  · intro a
    show h (v a) ∈ O
    rw [hv]
    exact hXO (v_mem_adjoin_chartGenerators _)
  · intro a f hf
    show h (i f / v a) ∈ O
    rw [map_div₀, hv]
    exact hXO (div_mem_adjoin_chartGenerators (i := h.comp i) (e (Sum.inl a)) hf)

theorem idealSheaf_eq_spanIn_map_of_isCube (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a)))) {R : Subalgebra k A.K}
    (hR : R ∈ A.F.X) {g : A.K} (hg : A.F.π R = spanIn R {g}) {R' : Subalgebra k B.K} (hR'B : R' ∈ B.F.X)
    (hd' : Dominates R' (R.map i)) : B.F.π R' = spanIn R' {i g} := by
  rw [hb.π_eq R' hR'B, pullbackIdeal_eq_spanIn_image L.var A.F.var i hR (NormalizedBlowupUniversalProperties.isLocalSubalgebra_of_mem L.base L.var B.F.var hR'B) hd', hg,
    spanIn_image_spanIn_singleton (map_mem_of_dominates hd')]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation

end CubeChartComp

section MonomialCube

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {A B C : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem exists_dominates_mem_spec_cubeChart_of_isCube (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    {R'' : Subalgebra k C.K} (hR'' : R'' ∈ C.F.X) :
    ∃ R ∈ A.F.X, ∃ R' ∈ B.F.X, Dominates R' (R.map i) ∧ Dominates R'' (R'.map h) ∧
      R'' ∈ spec (cubeChart h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) := by
  have hB := L.base
  rw [hc.X_eq] at hR''
  obtain ⟨R, hR, hd, hs⟩ := mem_monomialCube.1 hR''
  obtain ⟨g, hg⟩ := A.pp R hR
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R'' := (hB.spec_iff.1 hs).1
  have hN : IsNormal R'' := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hB _) hs
  have hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ R'' := NormalizedBlowupProperties.le_of_mem_spec hs
  have hDB : cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))) ≤ R''.comap h :=
    fun x hx => hDC (map_mem_cubeChart_comp L hv R x hx)
  obtain ⟨R', ⟨hR's, hSR'⟩, -⟩ := hB.centre (isLocalSubalgebra_comap h hloc) hDB
  have hDB' := NormalizedBlowupProperties.le_of_mem_spec hR's
  have hRm : R.map i ≤ R' := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy; exact hDB' (adjoin_chartGenerators_le_cubeChart (map_mem_adjoin_chartGenerators hx))
  have hd' : Dominates R' (R.map i) := by
    refine ⟨hRm, ?_⟩
    rintro y ⟨hy, hnu⟩
    refine ⟨hRm hy, fun hu => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have h1 : (h.comp i) x ∈ nonUnitsIn R'' := hd.2 ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩,
      fun hu' => hnu ((isUnitIn_map_iff i).2 ((isUnitIn_map_iff (h.comp i)).1 hu'))⟩
    exact h1.2 ((isUnitIn_comap_iff h).1 ⟨hSR'.1 hu.1, hu.2.1, hSR'.1 hu.2.2⟩)
  have hR'B : R' ∈ B.F.X := by rw [hb.X_eq]; exact ⟨R, hR, hd', hR's⟩
  have hπ := idealSheaf_eq_spanIn_map_of_isCube L hb hR hg hR'B hd'
  have hd'' : Dominates R'' (R'.map h) := dominates_map_of_dominates_comap h hSR'
  refine ⟨R, hR, R', hR'B, hd', hd'', ?_⟩
  exact hB.mid hs (NormalizedBlowupProperties.normalization_mono hB (adjoin_chartGenerators_comp_le hv hg hd' hDB' hπ)) (cubeChart_le_of_cubeChart_comp_le L hg hπ hN hDC (map_mem_of_dominates hd''))

theorem mem_space_of_mem_monomialCube (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    {R'' : Subalgebra k C.K}
    (h2 : R'' ∈ monomialCube h B.F.X B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) :
    R'' ∈ C.F.X := by
  have hB := L.base
  obtain ⟨R', hR'B, hd'', hE⟩ := mem_monomialCube.1 h2
  have hR'B' := hR'B
  rw [hb.X_eq] at hR'B'
  obtain ⟨R, hR, hd', hR's⟩ := mem_monomialCube.1 hR'B'
  obtain ⟨g, hg⟩ := A.pp R hR
  have hπ := idealSheaf_eq_spanIn_map_of_isCube L hb hR hg hR'B hd'
  have hDB' := NormalizedBlowupProperties.le_of_mem_spec hR's
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R'' := (hB.spec_iff.1 hE).1
  have hEle := NormalizedBlowupProperties.le_of_mem_spec hE
  have hDCE := NormalizedBlowupProperties.normalization_mono hB (adjoin_chartGenerators_comp_le (ι := ι) (κ := κ) (ι' := ι') (e := e) hv hg hd' hDB' hπ)
  have hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ R'' := hDCE.trans hEle
  obtain ⟨R₀, ⟨hR₀s, hdR₀⟩, -⟩ := hB.centre hloc hDC
  have hN₀ : IsNormal R₀ := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hB _) hR₀s
  have hDC₀ := NormalizedBlowupProperties.le_of_mem_spec hR₀s
  have hChartMapMem : ∀ y ∈ R', h y ∈ R₀ := by
    intro y hy
    obtain ⟨a, ha, b, hb', hu, rfl⟩ := ((hB.spec_iff.1 hR's).2).2 y hy
    have hu'' : IsUnitIn R'' (h b) := by
      have := (isUnitIn_map_iff h).2 hu
      exact ⟨hd''.1 this.1, this.2.1, hd''.1 this.2.2⟩
    have hu₀ : IsUnitIn R₀ (h b) := NormalizedBlowupProperties.isUnitIn_of_dominates hdR₀ (hDC₀ (map_mem_cubeChart_comp L hv R b hb')) hu''
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (hDC₀ (map_mem_cubeChart_comp L hv R a ha)) hu₀.2.2
  have hER₀ := cubeChart_le_of_cubeChart_comp_le (ι := ι) (κ := κ) (ι' := ι') (e := e) L hg hπ hN₀ hDC₀ hChartMapMem
  have heq : R'' = R₀ := NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hB hE hER₀ hdR₀
  rw [hc.X_eq]
  refine ⟨R, hR, ?_, by rw [heq]; exact hR₀s⟩
  rw [← Subalgebra.map_map]
  exact dominates_trans hd'' (dominates_map h hd')

theorem space_eq_monomialCube (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    C.F.X = monomialCube h B.F.X B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b))) := by
  ext R''
  refine ⟨fun hR => ?_, mem_space_of_mem_monomialCube L hb hc hv⟩
  obtain ⟨_, _, R', hR', -, hd, hs⟩ := exists_dominates_mem_spec_cubeChart_of_isCube L hb hc hv hR
  exact ⟨R', hR', hd, hs⟩

theorem boundaryIdeal_eq_pullbackIdeal (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    ∀ R'' ∈ C.F.X, C.F.π R'' = pullbackIdeal h B.F.X B.F.π R'' := by
  intro R'' hR''
  obtain ⟨R, hR, R', hR'B, hd', hd'', -⟩ := exists_dominates_mem_spec_cubeChart_of_isCube L hb hc hv hR''
  obtain ⟨g, hg⟩ := A.pp R hR
  have hπ := idealSheaf_eq_spanIn_map_of_isCube L hb hR hg hR'B hd'
  have hloc := NormalizedBlowupUniversalProperties.isLocalSubalgebra_of_mem L.base L.var C.F.var hR''
  have hdd : Dominates R'' (R.map (h.comp i)) := by
    rw [← Subalgebra.map_map]; exact dominates_trans hd'' (dominates_map h hd')
  rw [hc.π_eq R'' hR'', pullbackIdeal_eq_spanIn_image L.var A.F.var (h.comp i) hR hloc hdd,
    pullbackIdeal_eq_spanIn_image L.var B.F.var h hR'B hloc hd'', hg, hπ, spanIn_image_spanIn_singleton (map_mem_of_dominates hdd),
    spanIn_image_spanIn_singleton (map_mem_of_dominates hd'')]
  rfl
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation

end MonomialCube

section FixingVariablesComp

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ringHom_eq_of_eq_on_adjoin_eq_top {L : Type u} [CommRing L] (f g : K →+* L) (S : Set K) (hS : IntermediateField.adjoin k S = ⊤)
    (hk : ∀ c : k, f (algebraMap k K c) = g (algebraMap k K c)) (hfg : ∀ x ∈ S, f x = g x) (x : K) :
    f x = g x := by
  let F : IntermediateField k K :=
    { carrier := {x | f x = g x}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, map_mul, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_add, map_add, ha, hb]
      zero_mem' := by simp
      algebraMap_mem' := hk
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at *
        by_cases h0 : a = 0
        · simp [h0]
        · have h1 : g a * g a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
          have h2 : f a⁻¹ * f a = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
          calc f a⁻¹ = f a⁻¹ * (g a * g a⁻¹) := by rw [h1, mul_one]
            _ = (f a⁻¹ * f a) * g a⁻¹ := by rw [ha]; ring
            _ = g a⁻¹ := by rw [h2, one_mul] }
  have hle : IntermediateField.adjoin k S ≤ F := IntermediateField.adjoin_le_iff.2 hfg
  rw [hS] at hle
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K))

theorem presentationsAt_subset_of_dominates {V : BirationalSpace k K} (m : PresentationFamily V) {T U : Subalgebra k K} (hd : Dominates T U) : m.presentationsAt U ⊆ m.presentationsAt T := by
  rintro p ⟨j, rfl, R₀, hR₀, hdom⟩
  exact ⟨j, rfl, R₀, hR₀, dominates_trans hd hdom⟩

theorem presentationsAt_subset_of_dominates_of_mem (hV : VarietyProperties k) {V : BirationalSpace k K} (hX : IsNormalSeparatedVariety V) (m : PresentationFamily V) {T U : Subalgebra k K} (hU : U ∈ V)
    (hT : BirationalSubalgebras.IsLocalSubalgebra T) (hd : Dominates T U) : m.presentationsAt T ⊆ m.presentationsAt U := by
  rintro p ⟨j, rfl, R₀, hR₀, hdom⟩
  have h0 : R₀ ∈ V := (m.chart j).2.1 hR₀
  have heq : R₀ = U := hV.dom_eq hX h0 hU hT hdom hd
  subst heq
  exact ⟨j, rfl, R₀, hR₀, dominates_refl _⟩

theorem dominates_comap_comap (i : K →ₐ[k] K') {S R' : Subalgebra k K'} (hd : Dominates S R') :
    Dominates (S.comap i) (R'.comap i) := by
  refine ⟨fun x hx => hd.1 hx, ?_⟩
  rintro x ⟨hx, hnu⟩
  have hm : i x ∈ nonUnitsIn S := hd.2 ⟨hx, fun hu => hnu ((isUnitIn_comap_iff i).2 hu)⟩
  exact ⟨hm.1, fun hu => hm.2 ((isUnitIn_comap_iff i).1 hu)⟩

theorem forall₂_of_forall₂_of_forall₂ {α β γ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {S : β → γ → Prop}
    (H : ∀ a b c, P a b → Q a c → S b c) :
    ∀ {la : List α} {lb : List β} {lc : List γ}, List.Forall₂ P la lb → List.Forall₂ Q la lc → List.Forall₂ S lb lc
  | _, _, _, List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _, _, _, List.Forall₂.cons h1 t1, List.Forall₂.cons h2 t2 =>
    List.Forall₂.cons (H _ _ _ h1 h2) (forall₂_of_forall₂_of_forall₂ H t1 t2)
end

section
variable {k : Type u} [Field k] {K₁ K₂ K₃ : Type u} [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]
  [Field K₃] [Algebra k K₃] {ι κ ι' : Type} {e : ι ⊕ κ ≃ ι'}

theorem inducesFixingVariables_of_comp {i : K₁ →ₐ[k] K₂} {h : K₂ →ₐ[k] K₃} {v : ι → K₂} {v' : ι' → K₃}
    (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    {p : LocalPresentation k K₁} {p' : LocalPresentation k K₂} {p'' : LocalPresentation k K₃} (H1 : InducesFixingVariables i v p p') (H2 : InducesFixingVariables (h.comp i) v' p p'') :
    InducesFixingVariables h (fun b => v' (e (Sum.inr b))) p' p'' := by
  cases p with | mk N τ id0 T ε fixT =>
  cases p' with | mk N' τ' id0' T' ε' fixT' =>
  cases p'' with | mk N'' τ'' id0'' T'' ε'' fixT'' =>
  obtain ⟨⟨hN1, hε1, ⟨_, hT1⟩, hc1⟩, hv1⟩ := H1
  obtain ⟨⟨hN2, hε2, ⟨_, hT2⟩, hc2⟩, hv2⟩ := H2
  simp only at hN1 hN2 hε1 hε2 hT1 hT2 hc1 hc2 hv1 hv2 ⊢
  subst hN1 hN2
  have hg : ∀ x ∈ Set.range i ∪ Set.range v, (τ''.toRingHom.comp h.toRingHom) x =
      ((MvPowerSeries.map h.toRingHom).comp τ'.toRingHom) x := by
    rintro _ (⟨y, rfl⟩ | ⟨a, rfl⟩)
    · ext d
      have h1 := (hc1 ⟨y, trivial⟩ d).2
      have h2 := (hc2 ⟨y, trivial⟩ d).2
      simp at h1 h2
      simp [MvPowerSeries.coeff_map, h1, h2]
    · simp [hv a, hv1 a, MvPowerSeries.map_C, hv2]
  have key : ∀ x : K₂, τ'' (h x) = MvPowerSeries.map h.toRingHom (τ' x) :=
    ringHom_eq_of_eq_on_adjoin_eq_top (τ''.toRingHom.comp h.toRingHom) ((MvPowerSeries.map h.toRingHom).comp τ'.toRingHom)
      _ hgen (fun c => hg _ (Or.inl ⟨algebraMap k K₁ c, i.commutes c⟩)) hg
  refine ⟨⟨rfl, fun a => ?_, ⟨trivial, ?_⟩, fun f d => ⟨trivial, ?_⟩⟩, fun b => hv2 (e (Sum.inr b))⟩
  · simp [hε1, hε2]
  · simp at hT1 hT2 ⊢; rw [hT2, hT1]
  · simp [key, MvPowerSeries.coeff_map]
end

section
variable {k : Type u} [Field k] {A B C : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem liftsFamilies_of_isCube (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    LiftsFamilies h (fun b => v' (e (Sum.inr b))) B.c.M C.c.M := by
  have hB := L.base
  have hV := L.var
  unfold LiftsFamilies
  refine forall₂_of_forall₂_of_forall₂ (fun mA mB mC P Q => ?_) hb.lifts hc.lifts
  intro R'' hR''
  obtain ⟨R, hR, R', hR'B, hd', hd'', -⟩ := exists_dominates_mem_spec_cubeChart_of_isCube L hb hc hv hR''
  have hloc := NormalizedBlowupUniversalProperties.isLocalSubalgebra_of_mem hB hV C.F.var hR''
  have hSR' : Dominates (R''.comap h) R' := dominates_comap_of_dominates_map h hd''
  have hSloc : BirationalSubalgebras.IsLocalSubalgebra (R''.comap h) := isLocalSubalgebra_comap h hloc
  have hcc : R''.comap (h.comp i) = (R''.comap h).comap i := by ext x; exact Iff.rfl
  have hT : Dominates (R''.comap (h.comp i)) (R'.comap i) := by rw [hcc]; exact dominates_comap_comap i hSR'
  have hTR : Dominates (R'.comap i) R := dominates_comap_of_dominates_map i hd'
  have hTloc : BirationalSubalgebras.IsLocalSubalgebra (R''.comap (h.comp i)) := isLocalSubalgebra_comap _ hloc
  obtain ⟨PB1, PB2⟩ := P R' hR'B
  obtain ⟨QC1, QC2⟩ := Q R'' hR''
  constructor
  · intro p'' hp''
    obtain ⟨p, hp, hI2⟩ := QC1 p'' hp''
    have hp1 : p ∈ mA.presentationsAt R := presentationsAt_subset_of_dominates_of_mem hV A.F.var mA hR hTloc (dominates_trans hT hTR) hp
    obtain ⟨p', hp', hI1⟩ := PB2 p (presentationsAt_subset_of_dominates mA hTR hp1)
    exact ⟨p', presentationsAt_subset_of_dominates mB hSR' hp', inducesFixingVariables_of_comp hv hb.gen hI1 hI2⟩
  · intro p' hp'
    have hp'1 : p' ∈ mB.presentationsAt R' := presentationsAt_subset_of_dominates_of_mem hV B.F.var mB hR'B hSloc hSR' hp'
    obtain ⟨p, hp, hI1⟩ := PB1 p' hp'1
    obtain ⟨p'', hp'', hI2⟩ := QC2 p (presentationsAt_subset_of_dominates mA hT hp)
    exact ⟨p'', hp'', inducesFixingVariables_of_comp hv hb.gen hI1 hI2⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation

end FixingVariablesComp

section AlgebraicIndependenceComp

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K₁ K₂ K₃ : Type u} [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]
  [Field K₃] [Algebra k K₃] {ι κ ι' : Type} {e : ι ⊕ κ ≃ ι'}

theorem adjoin_eq_top_of_adjoin_comp_eq_top {i : K₁ →ₐ[k] K₂} {h : K₂ →ₐ[k] K₃} {v : ι → K₂} {v' : ι' → K₃}
    (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    (hc : IntermediateField.adjoin k (Set.range (h.comp i) ∪ Set.range v') = ⊤) :
    IntermediateField.adjoin k (Set.range h ∪ Set.range (fun b => v' (e (Sum.inr b)))) = ⊤ := by
  rw [eq_top_iff, ← hc, IntermediateField.adjoin_le_iff]
  rintro _ (⟨y, rfl⟩ | ⟨a', rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i y, rfl⟩)
  · obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a => rw [← hv a]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨v a, rfl⟩)
    | inr b => exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)

theorem algebraicIndependent_of_algebraicIndependent_comp {i : K₁ →ₐ[k] K₂} {h : K₂ →ₐ[k] K₃} {v : ι → K₂} {v' : ι' → K₃}
    (hv : ∀ a, h (v a) = v' (e (Sum.inl a)))
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (hind : AlgebraicIndependent (h.comp i).fieldRange v') :
    AlgebraicIndependent h.fieldRange (fun b => v' (e (Sum.inr b))) := by
  set F := (h.comp i).fieldRange
  set x : ι → K₃ := fun a => v' (e (Sum.inl a)) with hx
  set y : κ → K₃ := fun b => v' (e (Sum.inr b)) with hy
  have H1 : AlgebraicIndependent F (Sum.elim y x) := by
    have := hind.comp (e ∘ (Equiv.sumComm κ ι)) (e.injective.comp (Equiv.sumComm κ ι).injective)
    convert this using 1
    funext c; cases c <;> rfl
  have H2 : AlgebraicIndependent (Algebra.adjoin F (Set.range x)) y :=
    (AlgebraicIndependent.sumElim_iff.1 H1).2
  have H3 : AlgebraicIndependent (IntermediateField.adjoin F (Set.range x)) y :=
    IntermediateField.algebraicIndependent_adjoin_iff.2 H2
  have hsub : ∀ z ∈ h.fieldRange, z ∈ IntermediateField.adjoin F (Set.range x) := by
    have hle : (⊤ : IntermediateField k K₂) ≤
        ((IntermediateField.adjoin F (Set.range x)).restrictScalars k).comap h := by
      rw [← hgen, IntermediateField.adjoin_le_iff]
      rintro _ (⟨w, rfl⟩ | ⟨a, rfl⟩)
      · show h (i w) ∈ (IntermediateField.adjoin F (Set.range x)).restrictScalars k
        rw [IntermediateField.mem_restrictScalars]
        have hw : h (i w) ∈ F := AlgHom.mem_fieldRange.2 ⟨w, rfl⟩
        have : (h (i w)) = algebraMap F K₃ ⟨h (i w), hw⟩ := rfl
        rw [this]; exact IntermediateField.algebraMap_mem _ _
      · show h (v a) ∈ (IntermediateField.adjoin F (Set.range x)).restrictScalars k
        rw [IntermediateField.mem_restrictScalars, hv a]
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    intro z hz
    obtain ⟨w, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have := hle (IntermediateField.mem_top : w ∈ (⊤ : IntermediateField k K₂))
    exact (IntermediateField.mem_restrictScalars k).1 this
  let f : h.fieldRange →+* IntermediateField.adjoin F (Set.range x) :=
    { toFun := fun r => ⟨r.1, hsub r.1 r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact AlgebraicIndependent.of_ringHom_of_comp_eq (f := f) (g := RingHom.id K₃) (H := H3)
    (hf := fun a b hab => by have h1 := congrArg Subtype.val hab; exact Subtype.ext h1) (h := RingHom.ext fun r => rfl)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation

end AlgebraicIndependenceComp

section MonomialComponent

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j j' : ℕ}

theorem eq_of_sum_eq_of_mem_component (G : TorusGrading k K' j') (U : Finset (Fin j' → ℤ)) (a b : (Fin j' → ℤ) → K')
    (ha : ∀ w, a w ∈ G.pc w) (hb : ∀ w, b w ∈ G.pc w) (hs : ∑ w ∈ U, a w = ∑ w ∈ U, b w) :
    ∀ w ∈ U, a w = b w := by
  classical
  intro w₀ hw₀
  have hc : ∀ w, a w - b w ∈ G.pc w := fun w => sub_mem (ha w) (hb w)
  have h0 : ∑ w ∈ U, (a w - b w) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  rw [← Finset.add_sum_erase U _ hw₀] at h0
  have h1 : a w₀ - b w₀ = -∑ w ∈ U.erase w₀, (a w - b w) := eq_neg_of_add_eq_zero_left h0
  have h2 : a w₀ - b w₀ ∈ ⨆ (w) (_ : w ≠ w₀), G.pc w := by
    rw [h1]
    refine neg_mem (Submodule.sum_mem _ fun w hw => ?_)
    exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hw) (hc w))
  have := (Submodule.disjoint_def.1 (G.indep w₀)) _ (hc w₀) h2
  exact sub_eq_zero.1 this

theorem exists_finset_sum_eq_of_mem_iSup {ι₀ : Type} [DecidableEq ι₀] (M : ι₀ → Submodule k K') {x : K'} (hx : x ∈ ⨆ n, M n) :
    ∃ (s : Finset ι₀) (q : ι₀ → K'), (∀ n, q n ∈ M n) ∧ (∀ n ∉ s, q n = 0) ∧ x = ∑ n ∈ s, q n := by
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ x).1 hx
  refine ⟨f.support, fun n => f n, fun n => (f n).2, fun n hn => ?_, ?_⟩
  swap
  · rw [← hf]; rfl
  rw [DFinsupp.mem_support_iff, not_not] at hn
  simp [hn]

variable (i : K →ₐ[k] K') (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (v : ι → K')

def baseExponents (m : Fin j' → ℤ) : Fin j → ℤ := fun x => m (σ.symm (Sum.inl x))
def cubeExponents (m : Fin j' → ℤ) : ι → ℤ := fun a => m (σ.symm (Sum.inr a))
def monomial (m : Fin j' → ℤ) : K' := ∏ a, v a ^ cubeExponents σ m a
def monomialComponent (m : Fin j' → ℤ) : Submodule k K' :=
  (G.pc (baseExponents σ m)).map ((LinearMap.mulRight k (monomial σ v m)).comp i.toLinearMap)
def gradedSpan : Submodule k K' := ⨆ m, monomialComponent i G σ v m

variable {i G G' σ v}

theorem mem_monomialComponent {m : Fin j' → ℤ} {y : K'} : y ∈ monomialComponent i G σ v m ↔ ∃ f ∈ G.pc (baseExponents σ m), y = i f * monomial σ v m := by
  unfold monomialComponent; rw [Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, by simp⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, by simp⟩

theorem fst_split_sumElim_comp (l : Fin j → ℤ) (e : ι → ℤ) : baseExponents σ (fun b => Sum.elim l e (σ b)) = l := by
  funext x; simp [baseExponents]
theorem snd_split_sumElim_comp (l : Fin j → ℤ) (e : ι → ℤ) : cubeExponents σ (fun b => Sum.elim l e (σ b)) = e := by
  funext x; simp [cubeExponents]
theorem sumElim_split_comp_eq (m : Fin j' → ℤ) : (fun b => Sum.elim (baseExponents σ m) (cubeExponents σ m) (σ b)) = m := by
  funext b
  rcases hb : σ b with x | a
  · simp only [Sum.elim_inl, baseExponents]; rw [← hb, Equiv.symm_apply_apply]
  · simp only [Sum.elim_inr, cubeExponents]; rw [← hb, Equiv.symm_apply_apply]

theorem monomialComponent_le_component (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    (m : Fin j' → ℤ) : monomialComponent i G σ v m ≤ G'.pc m := by
  intro y hy
  obtain ⟨f, hf, rfl⟩ := mem_monomialComponent.1 hy
  have := hwt (baseExponents σ m) (cubeExponents σ m) f hf
  rwa [sumElim_split_comp_eq] at this

theorem monomial_add (hv0 : ∀ a, v a ≠ 0) (m m' : Fin j' → ℤ) : monomial σ v (m + m') = monomial σ v m * monomial σ v m' := by
  unfold monomial cubeExponents
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Pi.add_apply]
  exact zpow_add₀ (hv0 a) _ _

theorem mul_mem_monomialComponent (hv0 : ∀ a, v a ≠ 0) {m m' : Fin j' → ℤ} {x y : K'} (hx : x ∈ monomialComponent i G σ v m)
    (hy : y ∈ monomialComponent i G σ v m') : x * y ∈ monomialComponent i G σ v (m + m') := by
  obtain ⟨f, hf, rfl⟩ := mem_monomialComponent.1 hx
  obtain ⟨f', hf', rfl⟩ := mem_monomialComponent.1 hy
  refine mem_monomialComponent.2 ⟨f * f', G.mul _ _ _ _ hf hf', ?_⟩
  rw [monomial_add hv0, map_mul]; ring

theorem mul_mem_gradedSpan (hv0 : ∀ a, v a ≠ 0) {x y : K'} (hx : x ∈ gradedSpan i G σ v) (hy : y ∈ gradedSpan i G σ v) :
    x * y ∈ gradedSpan i G σ v := by
  refine Submodule.iSup_induction (monomialComponent i G σ v) (motive := fun x => x * y ∈ gradedSpan i G σ v) hx
    (fun m x hxm => ?_) (by simp) (fun x x' h1 h2 => by rw [add_mul]; exact add_mem h1 h2)
  refine Submodule.iSup_induction (monomialComponent i G σ v) (motive := fun y => x * y ∈ gradedSpan i G σ v) hy
    (fun m' y hym => Submodule.mem_iSup_of_mem (m + m') (mul_mem_monomialComponent hv0 hxm hym)) (by simp)
    (fun y y' h1 h2 => by rw [mul_add]; exact add_mem h1 h2)

theorem one_mem_gradedSpan : (1 : K') ∈ gradedSpan i G σ v := by
  refine Submodule.mem_iSup_of_mem 0 (mem_monomialComponent.2 ⟨1, G.one, ?_⟩)
  simp [monomial, cubeExponents]

theorem map_mem_gradedSpan {x : K} (hx : x ∈ ⨆ l, G.pc l) : i x ∈ gradedSpan i G σ v := by
  refine Submodule.iSup_induction G.pc (motive := fun x => i x ∈ gradedSpan i G σ v) hx (fun l f hf => ?_) (by simp)
    (fun x x' h1 h2 => by rw [map_add]; exact add_mem h1 h2)
  refine Submodule.mem_iSup_of_mem (fun b => Sum.elim l 0 (σ b)) (mem_monomialComponent.2 ⟨f, by rwa [fst_split_sumElim_comp], ?_⟩)
  simp [monomial, snd_split_sumElim_comp]

theorem v_mem_gradedSpan (a : ι) : v a ∈ gradedSpan i G σ v := by
  classical
  refine Submodule.mem_iSup_of_mem (fun b => Sum.elim 0 (Pi.single a 1) (σ b))
    (mem_monomialComponent.2 ⟨1, by rw [fst_split_sumElim_comp]; exact G.one, ?_⟩)
  rw [map_one, one_mul, monomial, snd_split_sumElim_comp, Finset.prod_eq_single a (fun b _ hb => by simp [hb])
    (by simp)]
  simp
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation

end MonomialComponent

section GradedSpanDivision

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j j' : ℕ} {i : K →ₐ[k] K'} {G : TorusGrading k K j} {G' : TorusGrading k K' j'}
  {σ : Fin j' ≃ Fin j ⊕ ι} {v : ι → K'}

theorem exists_eq_div_of_mem_gradedSpan (hv0 : ∀ a, v a ≠ 0) (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (y : K') : ∃ P ∈ gradedSpan i G σ v, ∃ Q ∈ gradedSpan i G σ v, Q ≠ 0 ∧ y = P / Q := by
  let Fr : IntermediateField k K' :=
    { carrier := {x | ∃ P ∈ gradedSpan i G σ v, ∃ Q ∈ gradedSpan i G σ v, Q ≠ 0 ∧ x = P / Q}
      mul_mem' := by
        rintro _ _ ⟨P, hP, Q, hQ, hQ0, rfl⟩ ⟨P', hP', Q', hQ', hQ0', rfl⟩
        exact ⟨P * P', mul_mem_gradedSpan hv0 hP hP', Q * Q', mul_mem_gradedSpan hv0 hQ hQ', mul_ne_zero hQ0 hQ0',
          by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, one_mem_gradedSpan, 1, one_mem_gradedSpan, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨P, hP, Q, hQ, hQ0, rfl⟩ ⟨P', hP', Q', hQ', hQ0', rfl⟩
        exact ⟨P * Q' + Q * P', add_mem (mul_mem_gradedSpan hv0 hP hQ') (mul_mem_gradedSpan hv0 hQ hP'), Q * Q', mul_mem_gradedSpan hv0 hQ hQ',
          mul_ne_zero hQ0 hQ0', by rw [div_add_div _ _ hQ0 hQ0']⟩
      zero_mem' := ⟨0, zero_mem _, 1, one_mem_gradedSpan, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨algebraMap k K' c, by
          rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c one_mem_gradedSpan,
        1, one_mem_gradedSpan, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨P, hP, Q, hQ, hQ0, rfl⟩
        by_cases hP0 : P = 0
        · exact ⟨0, zero_mem _, 1, one_mem_gradedSpan, one_ne_zero, by simp [hP0]⟩
        · exact ⟨Q, hQ, P, hP, hP0, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ Fr := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
      exact ⟨i a, map_mem_gradedSpan ha, i b, map_mem_gradedSpan hb, (map_ne_zero i).2 hb0, by rw [map_div₀]⟩
    · exact ⟨v a, v_mem_gradedSpan a, 1, one_mem_gradedSpan, one_ne_zero, (div_one _).symm⟩
  rw [hgen] at hle
  exact hle (IntermediateField.mem_top : y ∈ (⊤ : IntermediateField k K'))

theorem exists_eq_mul_monomial_of_mem_component (hv0 : ∀ a, v a ≠ 0) (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    (m : Fin j' → ℤ) (y : K') (hy : y ∈ G'.pc m) : ∃ f ∈ G.pc (baseExponents σ m), y = i f * monomial σ v m := by
  classical
  obtain ⟨P, hP, Q, hQ, hQ0, rfl⟩ := exists_eq_div_of_mem_gradedSpan hv0 hgen y
  obtain ⟨sq, q, hq, hq0, rfl⟩ := exists_finset_sum_eq_of_mem_iSup (monomialComponent i G σ v) hQ
  obtain ⟨sp, p, hp, hp0, rfl⟩ := exists_finset_sum_eq_of_mem_iSup (monomialComponent i G σ v) hP
  obtain ⟨n₀, hn₀, hqn₀⟩ : ∃ n ∈ sq, q n ≠ 0 := by
    by_contra hc; simp only [not_exists, not_and, not_not] at hc; exact hQ0 (Finset.sum_eq_zero hc)
  set yy := (∑ n ∈ sp, p n) / ∑ n ∈ sq, q n with hyy
  have hyQ : yy * ∑ n ∈ sq, q n = ∑ n ∈ sp, p n := div_mul_cancel₀ _ hQ0
  set U := sq.image (· + m) ∪ sp with hU
  have ha : ∀ w, yy * q (w - m) ∈ G'.pc w := by
    intro w
    have := G'.mul m (w - m) _ _ hy (monomialComponent_le_component hwt _ (hq (w - m)))
    have e : m + (w - m) = w := by abel
    rwa [e] at this
  have hs : ∑ w ∈ U, yy * q (w - m) = ∑ w ∈ U, p w := by
    have e1 : ∑ w ∈ U, yy * q (w - m) = ∑ w ∈ sq.image (· + m), yy * q (w - m) := by
      refine (Finset.sum_subset Finset.subset_union_left fun w _ hw => ?_).symm
      have : w - m ∉ sq := fun h => hw (Finset.mem_image.2 ⟨w - m, h, by abel⟩)
      rw [hq0 _ this, mul_zero]
    have e2 : ∑ w ∈ U, p w = ∑ w ∈ sp, p w :=
      (Finset.sum_subset Finset.subset_union_right fun w _ hw => hp0 w hw).symm
    rw [e1, e2, Finset.sum_image (fun a _ b _ h => add_right_cancel h), ← hyQ, Finset.mul_sum]
    simp
  have h1 := eq_of_sum_eq_of_mem_component G' U _ p ha (fun w => monomialComponent_le_component hwt _ (hp w)) hs (n₀ + m)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn₀))
  simp only [add_sub_cancel_right] at h1
  obtain ⟨f₀, hf₀, hq₀⟩ := mem_monomialComponent.1 (hq n₀)
  obtain ⟨f₁, hf₁, hp₁⟩ := mem_monomialComponent.1 (hp (n₀ + m))
  have hf₀0 : f₀ ≠ 0 := by rintro rfl; apply hqn₀; rw [hq₀]; simp
  have hP0 : monomial σ v n₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hv0 a)
  refine ⟨f₁ * f₀⁻¹, ?_, ?_⟩
  · have := G.mul _ _ _ _ hf₁ (G.inv _ _ hf₀)
    convert this using 2
    funext x; simp only [baseExponents, Pi.add_apply, Pi.neg_apply]; ring
  · have hyy' : yy = p (n₀ + m) / q n₀ := eq_div_of_mul_eq hqn₀ h1
    rw [hyy', hq₀, hp₁, monomial_add hv0, map_mul, map_inv₀]
    have hi0 : i f₀ ≠ 0 := (map_ne_zero i).2 hf₀0
    field_simp
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation

end GradedSpanDivision

end GradedSpanDivision

section CubeSelfOfEmpty

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isCubeSelfOfEmpty_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (_FC : FamilyHypotheses k) : IsCubeSelfOfEmpty k := by
  intro A ι _ _ v N
  have hB := L.base
  have hV := L.var
  have hX := A.F.var
  refine ⟨fun a => isEmptyElim a, algebraicIndependent_empty_type, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  · ext R'
    simp only [monomialCube, Subalgebra.map_id, Set.range_eq_empty, Set.union_empty, Set.iUnion_of_empty,
      Algebra.adjoin_eq, Set.mem_ofPred_eq]
    constructor
    · intro hR
      refine ⟨R', hR, dominates_refl _, ?_⟩
      rw [normalization_eq_self_of_isNormal hB (NormalizedBlowupUniversalProperties.normal_of_mem hB hV hX hR)]
      exact hB.self (NormalizedBlowupUniversalProperties.isLocalSubalgebra_of_mem hB hV hX hR)
    · rintro ⟨R, hR, hd, hs⟩
      rw [normalization_eq_self_of_isNormal hB (NormalizedBlowupUniversalProperties.normal_of_mem hB hV hX hR)] at hs
      rwa [NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hB hs le_rfl hd]
  · intro R' hR'
    rw [pullbackIdeal_eq_spanIn_image hV hX _ hR' (NormalizedBlowupUniversalProperties.isLocalSubalgebra_of_mem hB hV hX hR')
      (by rw [Subalgebra.map_id]; exact dominates_refl _)]
    simp only [AlgHom.coe_id, Set.image_id]
    exact (spanIn_eq_of_isCoherentIdeal hV hX A.F.idl hR').symm
  · refine ⟨(Equiv.sumEmpty (Fin A.j) ι).symm, fun l e f hf => ?_⟩
    simpa [Finset.univ_eq_empty] using hf
  · unfold LiftsFamilies
    rw [List.forall₂_same]
    intro m _ R' _
    have hc : R'.comap (AlgHom.id k A.K) = R' := by
      ext x
      exact Iff.rfl
    have hI : ∀ p : LocalPresentation k A.K, InducesFixingVariables (AlgHom.id k A.K) v p p := fun p =>
      ⟨⟨rfl, fun a => rfl, ⟨trivial, rfl⟩, fun f d => ⟨trivial, by simp⟩⟩, fun a => isEmptyElim a⟩
    rw [hc]
    exact ⟨fun p hp => ⟨p, hp, hI p⟩, fun p hp => ⟨p, hp, hI p⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end CubeSelfOfEmpty

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
universe u

namespace CubeCancellation
variable {k : Type u} [Field k] {A B C : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem exists_equiv_mul_monomial_mem_component_of_isCube (hb : IsCube A B i v (fun a => N' (e (Sum.inl a)))) (hc : IsCube A C (h.comp i) v' N')
    (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    ∃ σ : Fin C.j ≃ Fin B.j ⊕ κ, ∀ l (e' : κ → ℤ) f, f ∈ B.F.G.pc l →
      h f * ∏ b, (fun b => v' (e (Sum.inr b))) b ^ e' b ∈ C.F.G.pc (fun c => Sum.elim l e' (σ c)) := by
  obtain ⟨σ₁, hw1⟩ := hb.wt
  obtain ⟨σ₂, hw2⟩ := hc.wt
  have hv0 : ∀ a, v a ≠ 0 := fun a => hb.indep.ne_zero a
  refine ⟨σ₂.trans ((Equiv.sumCongr (Equiv.refl _) e.symm).trans ((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr σ₁.symm (Equiv.refl κ)))), fun l e' f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_eq_mul_monomial_of_mem_component hv0 hb.gen hw1 l f hf
  set E : ι' → ℤ := fun a' => Sum.elim (cubeExponents σ₁ l) e' (e.symm a') with hE
  have hprod : h (i g * monomial σ₁ v l) * ∏ b, v' (e (Sum.inr b)) ^ e' b = (h.comp i) g * ∏ a', v' a' ^ E a' := by
    rw [map_mul, monomial, map_prod, ← Equiv.prod_comp e, Fintype.prod_sum_type]
    simp [hE, map_zpow₀, hv, mul_assoc]
  simp only
  rw [hprod]
  have := hw2 (baseExponents σ₁ l) E g hg
  convert this using 2
  funext c
  rcases hc2 : σ₂ c with x | a'
  · simp [hc2, baseExponents]
  · obtain ⟨d, rfl⟩ := e.surjective a'
    cases d <;> simp [hc2, hE, cubeExponents]
end CubeCancellation

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeCancellation_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (_FC : FamilyHypotheses k) : CubeCancellation k := by
  intro A B C i h ι κ ι' _ _ _ e v v' N' hb hc hv
  exact ⟨fun a => hc.pos _, algebraicIndependent_of_algebraicIndependent_comp hv hb.gen hc.indep, adjoin_eq_top_of_adjoin_comp_eq_top hv hc.gen, space_eq_monomialCube L hb hc hv,
    boundaryIdeal_eq_pullbackIdeal L hb hc hv, exists_equiv_mul_monomial_mem_component_of_isCube hb hc hv, liftsFamilies_of_isCube L hb hc hv⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
