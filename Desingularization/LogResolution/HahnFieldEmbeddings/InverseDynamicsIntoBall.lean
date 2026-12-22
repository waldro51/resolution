module

public import Desingularization.LogResolution.HahnFieldEmbeddings.BoundaryParameterPreimages
public import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependenceOfGaussTuple
public import Desingularization.LogResolution.StableChartRefinement.ProductChartHenselization

@[expose] public section

section LocalHenselizationClosure

open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.AdditiveWords

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

namespace LocalHenselizationCharts

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem mem_closure_of_mem_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {g : Ω}
    (hg : g ∈ localHenselization κg (normValuation Ω) C.R) : g ∈ closure (L : Set Ω) :=
  LocalHenselization.localHenselization_subset_closure (fun _ hf => NNReal.coe_le_one.2 (C.valuation_le_one hf)) L
    (fun _ hf => MonomialElements.mem_of_mem_centerRing C hf) hg

theorem mem_centerRing_of_mem_closure {L F : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (hLF : L ≤ F) {N : ℕ} {a : Fin N → Ω}
    (hG : IsGaussTuple (normValuation Ω) F.val a 1) (f : centerSubalgebraSupAdjoin C a) (hf : (f : Ω) ∈ closure (F : Set Ω)) : (f : Ω) ∈ C.R := by
  have hGL : IsGaussTuple (normValuation Ω) L.val a 1 := MonomialElements.isGaussTuple_of_le hLF hG
  obtain ⟨g, hg, h, hh, h1, hfe⟩ := (f.2 : (f : Ω) ∈ centerLocalization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
  obtain ⟨G, rfl⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin C.R a hg
  obtain ⟨H, rfl⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin C.R a hh
  let ψ : C.R →+* F :=
    { toFun := fun x => ⟨x, hLF (MonomialElements.mem_of_mem_centerRing C x.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hψ : (F.val : F →+* Ω).comp ψ = (C.R.val : C.R →+* Ω) := rfl
  have hh1 : ‖MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H‖ = 1 := congrArg NNReal.toReal h1
  have hh0 : MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H ≠ 0 := by
    intro e
    rw [e, norm_zero] at hh1
    exact zero_ne_one hh1
  have hH0 : H ≠ 0 := by
    rintro rfl
    exact hh0 (by simp)
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hH0
  have hd' : ((H.coeff d : C.R) : Ω) ≠ 0 := fun e => hd (Subtype.ext e)
  have hc : (f : Ω) * (H.coeff d : C.R) - (G.coeff d : C.R) = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨e, he, hfe'⟩ := Metric.mem_closure_iff.1 hf ε hε
    rw [dist_eq_norm] at hfe'
    have h2 := hG.2 (MvPolynomial.C (⟨e, he⟩ : F) * MvPolynomial.map ψ H - MvPolynomial.map ψ G) d
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_map, hψ, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      MvPolynomial.coeff_map, Finset.prod_eq_one fun i _ => by simp, mul_one] at h2
    have h3 : ‖e * (H.coeff d : C.R) - (G.coeff d : C.R)‖ ≤ ‖e * MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H -
        MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a G‖ := NNReal.coe_le_coe.2 h2
    have h4 : e * MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H - MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a G =
        -((f - e) * MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H) := by
      rw [hfe]; field_simp; ring
    rw [h4, norm_neg, norm_mul, hh1, mul_one] at h3
    have h5 : ‖((f : Ω) - e) * (H.coeff d : C.R)‖ ≤ ‖(f : Ω) - e‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (NNReal.coe_le_one.2 (C.valuation_le_one (H.coeff d).2))
    rw [show (f : Ω) * (H.coeff d : C.R) - (G.coeff d : C.R) =
      (f - e) * (H.coeff d : C.R) + (e * (H.coeff d : C.R) - (G.coeff d : C.R)) by ring, zero_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h5.trans hfe'.le) (h3.trans hfe'.le))
  have hfL : (f : Ω) ∈ L := by
    have e : (f : Ω) = ((G.coeff d : C.R) : Ω) / ((H.coeff d : C.R) : Ω) := by
      rw [eq_div_iff hd']
      exact sub_eq_zero.1 hc
    rw [e]
    exact div_mem (MonomialElements.mem_of_mem_centerRing C (G.coeff d).2) (MonomialElements.mem_of_mem_centerRing C (H.coeff d).2)
  exact MonomialElements.mem_centerRing_of_mem_field C hGL f hfL

end LocalHenselizationCharts

end Desingularization.LogResolution.AdditiveWords

end LocalHenselizationClosure

section SpecializationClosure

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem apply_mem_closure_of_isSpecialisationAt [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hL : HenselianFunctionValuesMemHenselization k Ω) (hB : IsLargeHahnField k Ω)
    (Z : GaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ)
    (x : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : ϑ x ∈ closure ((adjoinTuple (adjoinTuple K ![Y.u]) Z.b : IntermediateField k Ω) : Set Ω) := by
  obtain ⟨B₂, hB₂, hR₂⟩ := X.secondChart_isCenterOfFiniteType
  obtain ⟨C₂', A₂', hC2⟩ := productChartExists (X := X) Z hB inferInstance inferInstance inferInstance B₂ hB₂ hR₂
  have hLh := mapsIntoHenselizationOfProductChart_of_henselianFunctionValues hL Z j hj hB inferInstance inferInstance inferInstance B₂ C₂' A₂' hB₂ hR₂ hC2 c ϑ hTh
  have hA := (isAffineModel_adjoinVars hB Z).1
  obtain ⟨g, hg, h, hh, hx⟩ := (hA.2.2 x).1 x.2
  have hgF : g ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (hA.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhF : h ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (hA.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  have e : x = ⟨g, hgF⟩ / ⟨h, hhF⟩ := Subtype.ext (by rw [hx]; rfl)
  rw [e, map_div₀]
  exact (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubfield.topologicalClosure.div_mem (mem_closure_of_mem_localHenselization C₂' (hLh _ hg))
    (mem_closure_of_mem_localHenselization C₂' (hLh _ hh))

theorem mem_centerRing_firstChart_of_mem_subalgebra [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hL : HenselianFunctionValuesMemHenselization k Ω) (hB : IsLargeHahnField k Ω)
    (Z : GaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (PushedBall.movedGround κg ϑ) (normValuation Ω) C'.R)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1)
    (f : centerSubalgebraSupAdjoin X.C₁ a) (hfS : (f : Ω) ∈ S) : (f : Ω) ∈ X.C₁.R := by
  have hfS' : (f : Ω) ∈ (S : Set Ω) := hfS
  rw [hS] at hfS'
  refine mem_centerRing_of_mem_closure X.C₁ (le_adjoinTuple_gaussVars Z) (MonomialElements.isGaussTuple_of_append_left hGa) f
    (closure_minimal ?_ isClosed_closure (mem_closure_of_mem_localHenselization C' hfS'))
  rintro _ ⟨x, rfl⟩
  exact apply_mem_closure_of_isSpecialisationAt hL hB Z j hj c ϑ hTh x

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords

end SpecializationClosure

section SecondChartCenteredPoint

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints.SecondChartExtension
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem centerSubalgebraAdjoin_firstChart_le_secondChart (X : ChartTower p K a FF ℓA) : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  rintro f ⟨g, hg, h, hh, h1, rfl⟩
  exact ⟨g, sup_le_sup_right h12 _ hg, h, sup_le_sup_right h12 _ hh, h1, rfl⟩

theorem exists_isCentredPoint_secondChart {κ' : Subfield Ω} (X : ChartTower p K a FF ℓA) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {L : IntermediateField k Ω}
    (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S)
    (hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization κ' (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1) (hS : (S : Set Ω) = localHenselization κ' (normValuation Ω) C'.R)
    (π : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (v : Fin N → Ω) (hv : ∀ i, ‖v i - a i‖ < 1) :
    ∃ π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂ ∧
      (∀ f : X.C₂.R, π₂ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f) = π (Subalgebra.inclusion hC2S f)) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → π₂ f = v i) := by
  let σ₀ : X.C₂.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion hC2S)
  have hσ : ∀ f : X.C₂.R, ‖σ₀ f - f‖ < 1 := fun f => norm_sub_lt_one_of_isInUnitBall hπ _
  obtain ⟨π₂, hπ₂1, hπ₂a, hπ₂c⟩ := exists_algHom_centerSubalgebraAdjoin_extend X.C₂ hG σ₀ hσ v hv
  refine ⟨π₂, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, hπ₂1, hπ₂a⟩
  · exact norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hG f) (hπ₂c f)
  · calc ‖π₂ f‖ = ‖(π₂ f - (f : Ω)) + (f : Ω)‖ := by rw [sub_add_cancel]
      _ ≤ max ‖π₂ f - (f : Ω)‖ ‖(f : Ω)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt (hπ₂c f) hf
  · have e : f = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ := Subtype.ext hf
    rw [e, hπ₂1]
    obtain ⟨ex, hex, hex1⟩ := hx2 i
    exact norm_apply_eq_of_isInUnitBall C' S hS π hπ (Subalgebra.inclusion hC2S ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩) ex hex hex1

theorem apply_ne_zero_of_norm_eq_one {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (φ : centerSubalgebraSupAdjoin C a →ₐ[k] Ω) (f : centerSubalgebraSupAdjoin C a)
    (h1 : ‖(f : Ω)‖ = 1) : φ f ≠ 0 := by
  obtain ⟨g, hg, h, hh, hn, hf⟩ := (f.2 : (f : Ω) ∈ centerLocalization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
  have hn' : ‖h‖ = 1 := by
    have e : ‖h‖₊ = 1 := hn
    rw [← coe_nnnorm, e]
    rfl
  have h0 : h ≠ 0 := by
    rintro rfl
    simp at hn'
  have hg1 : ‖g‖ = 1 := by
    rw [hf, norm_div, hn', div_one] at h1
    exact h1
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg1
  have hg1' : normValuation Ω g = 1 := by
    rw [MonomialElements.normValuation_eq_nnnorm]
    ext
    simp [hg1]
  let fi : centerSubalgebraSupAdjoin C a := ⟨h / g, ⟨h, hh, g, hg, hg1', rfl⟩⟩
  have e : f * fi = 1 := Subtype.ext (by
    show (f : Ω) * (h / g) = 1
    rw [hf]
    field_simp)
  intro e0
  have := congrArg φ e
  rw [map_mul, e0, zero_mul, map_one] at this
  exact zero_ne_one this

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords

end SecondChartCenteredPoint

section SecondChartRestriction

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints.SecondChartExtension
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_isRestrictionSecondChart_agreeing [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hL : HenselianFunctionValuesMemHenselization k Ω) (hB : IsLargeHahnField k Ω)
    (Z : GaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (PushedBall.movedGround κg ϑ) (normValuation Ω) C'.R)
    (hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (PushedBall.movedGround κg ϑ) (normValuation Ω) C'.R)
    (hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (PushedBall.movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1)
    (π : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (hPa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖P₁ f - a i‖ < 1) :
    ∃ Q₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω, IsRestrictionSecondChart X Q₁ ∧ (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → Q₁ f = π z) ∧
      ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → Q₁ f = P₁ f := by
  have hC2S : X.C₂.R ≤ S := fun f hf => mem_of_coe_eq_localHenselization C' S hS (hC2 f hf)
  have haR : ∀ i, a i ∈ centerSubalgebraSupAdjoin X.C₁ a := fun i =>
    MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := MonomialElements.isGaussTuple_of_le (le_adjoinTuple_gaussVars Z) (MonomialElements.isGaussTuple_of_append_left hGa)
  obtain ⟨Q₀, hQ₀, h1, ha⟩ := exists_isCentredPoint_secondChart X hGK C' S hC2S hx2 hS π hπ (fun i => P₁ ⟨a i, haR i⟩)
    (fun i => hPa i _ rfl)
  refine ⟨Q₀.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)), ⟨centerSubalgebraAdjoin_firstChart_le_secondChart X, Q₀, hQ₀, rfl⟩, fun f z hfz => ?_, fun i f hf => ?_⟩
  · have hf1 : (f : Ω) ∈ X.C₁.R := mem_centerRing_firstChart_of_mem_subalgebra hL hB Z j hj c ϑ hTh C' S hS hGa f (by rw [hfz]; exact z.2)
    have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
    rw [AlgHom.comp_apply]
    have e1 : Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f =
        Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨(f : Ω), h12 hf1⟩ := Subtype.ext rfl
    rw [e1, h1]
    exact congrArg π (Subtype.ext hfz)
  · have hf' : ((Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f : centerSubalgebraSupAdjoin X.C₂ a) : Ω) = a i := by
      rw [Subalgebra.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, ha i _ hf']
    exact congrArg P₁ (Subtype.ext hf.symm)

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords

end SecondChartRestriction

section InverseDynamicsIntoBall

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints.SecondChartExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

open Desingularization.LogResolution.AdditiveWords.LocalHenselizationCharts in
theorem inverseDynamicsMapsIntoBall_of_henselianFunctionValues (hL : HenselianFunctionValuesMemHenselization k Ω) : InverseDynamicsMapsIntoBall (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨HA, hA⟩ := henselianCommutesWithPoint_of_henselianFunctionValues hL Z j hj D H₀ hc
  obtain ⟨-, hΘ, hΘi, -, -, -, -, -, -, -, hB, hcs, hΩ, hk, -, -, hGa, -, -⟩ := hc
  have := hcs
  have := hΩ
  have := hk
  refine ⟨HA, fun c ϑ C' S hG hn hϑS π hπ P hPsi _ => ?_⟩
  have hA' := hA c ϑ C' S hG hn hϑS
  obtain ⟨hTh, -, -, hC2, hvl, hx2, hvm, hS⟩ := hG
  obtain ⟨Q₁, hQpt, hQ1, hQa'⟩ :=
    exists_isRestrictionSecondChart_agreeing hL hB Z j hj c ϑ hTh C' S hS hC2 hx2 hGa π hπ P.1 hPsi.2.1
  have hQa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖Q₁ f - a i‖ < 1 := fun i f hf => by
    rw [hQa' i f hf]
    exact hPsi.2.1 i f hf
  have hΘQ := hA' (Q₁, P.2) π hπ hQ1 hQa hPsi.2.2 hQpt
  rw [hΘ] at hΘQ
  have hq : ∀ i, ‖P.2 i‖ = ‖allGaussVars Z i‖ := fun i => by
    have hvS : allGaussVars Z i ∈ S := mem_of_coe_eq_localHenselization C' S hS (hvl i)
    rw [hPsi.2.2 i ⟨allGaussVars Z i, hvS⟩ rfl]
    obtain ⟨e, he, he1⟩ := hvm i
    rw [norm_apply_eq_of_isInUnitBall C' S hS π hπ ⟨allGaussVars Z i, hvS⟩ e he he1]
  have hsρ := nnnorm_specializedParameter_le_radius hB Z hj c P (hq 0) (hq j.succ)
  have hlc : specializedParameter Z j c (Q₁, P.2) = specializedParameter Z j c P := rfl
  rw [hlc] at hΘQ
  set s := specializedParameter Z j c P with hs
  have hlev : ∀ l ≤ 6, Q₁ ∈ X.Lev l := by
    obtain ⟨h, π₂, hπ₂, hcomp⟩ := hQpt
    have h6 : Q₁ ∈ X.Lev 6 := by
      rw [← hcomp]
      exact X.lev_top h π₂ hπ₂
    intro l hl
    induction hl using Nat.decreasingInduction with
    | self => exact h6
    | of_succ m _ ih => exact X.lev_anti m ih
  have hP1 : X.mΘ true s Q₁ = P.1 := by
    refine centerSubalgebraAdjoin_algHom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_)
      (fun f hf => apply_ne_zero_of_norm_eq_one X.C₁ P.1 f hf)
    · have hfF : (f : Ω) ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_adjoinTuple_gaussVars Z (MonomialElements.mem_of_mem_centerRing X.C₁ hf)
      let fF : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f, hfF⟩
      have hz := hϑS fF hf
      exact (hΘQ.1 fF f ⟨ϑ fF, hz⟩ hf rfl rfl).trans
        (hPsi.1 fF f ⟨ϑ fF, hz⟩ hf rfl rfl).symm
    · rw [(X.moves_apply_eq_of_mem_pointLevel_one Q₁ (hlev 1 (by norm_num)) i f hf).1 true s hsρ]
      exact hQa' i f hf
  rw [hΘi]
  have e : thetaMap Z false s P = (Q₁, P.2) := by
    refine Prod.ext ?_ rfl
    show X.mΘ false s P.1 = Q₁
    rw [← hP1]
    exact (X.m_inv Q₁ (hlev 2 (by norm_num)) true).1 s hsρ
  rw [e]
  exact ⟨π, hπ, hQ1, hQa, hPsi.2.2⟩

end Desingularization.LogResolution.AdditiveWords

end InverseDynamicsIntoBall
