module

public import Desingularization.LogResolution.PushedValuations.TorusStableChart
public import Desingularization.LogResolution.StableChartRefinement.LogNormalizer
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleAlgHomExtension
public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
public import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround

@[expose] public section

section ThirdChartBaseAlgHom

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace GaussGroundField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_embedding_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (b : centerSubring X.C₃) (f : adjoinTuple K ![Y.u])
    (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f - ((b : K) : Ω)‖ < 1 := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (MonomialElements.norm_fourthScale_mul_scaledParams_div_le_one Y)
    · have h0 := MonomialElements.nnnorm_le_one_of_mem_centerRing X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  rw [Y.Q_eq b f hf]
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one (X.h₄.hf b ⟨b, hb4⟩ rfl) _ hadm).1
  simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint] using h1

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have e : y = x + (y - x) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)]
  exact max_eq_left h.le

noncomputable def baseAlgHom (Y : PushedValuationWithFamilies X) : K →ₐ[k] Ω := Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))

theorem baseAlgHom_apply (Y : PushedValuationWithFamilies X) (z : K) : baseAlgHom Y z = Y.Q (inclusion le_sup_left z) := rfl

theorem baseAlgHom_mem_fieldRange (Y : PushedValuationWithFamilies X) (z : K) : baseAlgHom Y z ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem mem_of_mem_centerRing_thirdChart {z : Ω} (hz : z ∈ X.C₃.R) : z ∈ K := MonomialElements.mem_of_mem_centerRing X.C₃ hz

theorem norm_le_one_of_mem_centerRing {C : ValuationChart (normValuation Ω) K} {z : Ω} (hz : z ∈ C.R) : ‖z‖ ≤ 1 := by
  have := MonomialElements.nnnorm_le_one_of_mem_centerRing C hz; exact_mod_cast this

theorem norm_baseAlgHom_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) : ‖baseAlgHom Y z - z‖ < 1 :=
  norm_embedding_sub_lt_one Y ⟨z, hz⟩ _ rfl

theorem norm_baseAlgHom_le_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) : ‖baseAlgHom Y z‖ ≤ 1 := by
  have h1 : ‖baseAlgHom Y z‖ ≤ max ‖baseAlgHom Y z - z‖ ‖(z : Ω)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (baseAlgHom Y z - z) (z : Ω)
  exact h1.trans (max_le (norm_baseAlgHom_sub_lt_one Y z hz).le (norm_le_one_of_mem_centerRing hz))

theorem norm_baseAlgHom_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (h : ‖(z : Ω)‖ < 1) :
    ‖baseAlgHom Y z‖ < 1 := by
  have h1 : ‖baseAlgHom Y z‖ ≤ max ‖baseAlgHom Y z - z‖ ‖(z : Ω)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (baseAlgHom Y z - z) (z : Ω)
  exact h1.trans_lt (max_lt (norm_baseAlgHom_sub_lt_one Y z hz) h)

theorem norm_baseAlgHom_eq_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (h : ‖(z : Ω)‖ = 1) :
    ‖baseAlgHom Y z‖ = 1 := by
  have := norm_baseAlgHom_sub_lt_one Y z hz
  rw [← h]; exact norm_eq_of_norm_sub_lt (by rw [h]; exact this)

theorem norm_baseAlgHom_eq_of_isMonomial [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (hm : X.C₃.IsMonomial (z : Ω)) :
    ‖baseAlgHom Y z‖ = ‖(z : Ω)‖ :=
  MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨z, hz⟩ hm _ rfl

theorem baseAlgHom_ne_zero (Y : PushedValuationWithFamilies X) (z : K) (h : (z : Ω) ≠ 0) : baseAlgHom Y z ≠ 0 := by
  intro h0
  have : z = 0 := (map_eq_zero_iff (baseAlgHom Y) (baseAlgHom Y).toRingHom.injective).1 h0
  exact h (by rw [this]; rfl)

section
variable {L' : IntermediateField k Ω} (R : ValuationChart (normValuation Ω) L')

theorem monomialCoords_thirdChart_mem (l : Fin X.C₃.r) : X.C₃.x l ∈ K := mem_of_mem_centerRing_thirdChart (X.C₃.x_mem l).1
theorem paramCoords_thirdChart_mem (l : Fin X.C₃.c) : X.C₃.y l ∈ K := mem_of_mem_centerRing_thirdChart (X.C₃.y_mem l).1

theorem isMultipleOfFullMonomial_baseAlgHom_of_norm_lt_one (Y : PushedValuationWithFamilies X) (hR : ∀ z : K, (z : Ω) ∈ X.C₃.R → baseAlgHom Y z ∈ R.R)
    (hx : ∀ l, R.IsMultipleOfFullMonomial (baseAlgHom Y ⟨X.C₃.x l, monomialCoords_thirdChart_mem l⟩)) (hy : ∀ l, R.IsMultipleOfFullMonomial (baseAlgHom Y ⟨X.C₃.y l, paramCoords_thirdChart_mem l⟩)) :
    ∀ z : K, (z : Ω) ∈ X.C₃.R → ‖(z : Ω)‖ < 1 → R.IsMultipleOfFullMonomial (baseAlgHom Y z) := by
  intro z hz hz1
  have hw : normValuation Ω (z : Ω) < 1 := by
    show ‖(z : Ω)‖₊ < 1
    exact_mod_cast hz1
  obtain ⟨α, β, hα, hβ, he⟩ := X.C₃.max_eq z hz hw
  have hze : z = ∑ i, (⟨α i, mem_of_mem_centerRing_thirdChart (hα i)⟩ : K) * ⟨X.C₃.x i, monomialCoords_thirdChart_mem i⟩ +
      ∑ j, (⟨β j, mem_of_mem_centerRing_thirdChart (hβ j)⟩ : K) * ⟨X.C₃.y j, paramCoords_thirdChart_mem j⟩ := Subtype.ext (by simp [he])
  unfold ValuationChart.IsMultipleOfFullMonomial at hx hy ⊢
  rw [hze, map_add, map_sum, map_sum, add_div, Finset.sum_div, Finset.sum_div]
  refine R.R.add_mem (R.R.sum_mem fun i _ => ?_) (R.R.sum_mem fun j _ => ?_)
  · rw [map_mul, mul_div_assoc]; exact R.R.mul_mem (hR _ (hα i)) (hx i)
  · rw [map_mul, mul_div_assoc]; exact R.R.mul_mem (hR _ (hβ j)) (hy j)

theorem isMonomial_baseAlgHom [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (hR : ∀ z : K, (z : Ω) ∈ X.C₃.R → baseAlgHom Y z ∈ R.R)
    (hxm : ∀ l, R.IsMonomial (baseAlgHom Y ⟨X.C₃.x l, monomialCoords_thirdChart_mem l⟩)) :
    ∀ z : K, X.C₃.IsMonomial (z : Ω) → R.IsMonomial (baseAlgHom Y z) := by
  intro z hm
  obtain ⟨e, he, he1, m, hzm⟩ := hm
  have heK := mem_of_mem_centerRing_thirdChart he
  have hze : z = (⟨e, heK⟩ : K) * ∏ i, (⟨X.C₃.x i, monomialCoords_thirdChart_mem i⟩ : K) ^ m i := Subtype.ext (by
    rw [hzm, MulMemClass.coe_mul, IntermediateField.coe_prod]; congr 1)
  rw [hze, map_mul, map_prod]
  have h1 : ‖e‖ = 1 := by have := congrArg (fun x : ℝ≥0 => (x : ℝ)) he1; simpa using this
  refine MonomialElements.isMonomial_mul R (MonomialElements.isMonomial_of_nnnorm_eq_one R (hR _ he) (Subtype.ext (norm_baseAlgHom_eq_one Y ⟨e, heK⟩ he h1)))
    (MonomialElements.isMonomial_prod R _ _ fun i _ => ?_)
  rw [map_zpow₀]; exact MonomialElements.isMonomial_zpow R (hxm i) _

end

end GaussGroundField
end Desingularization.LogResolution.PushedBall.PushedRefinement

end ThirdChartBaseAlgHom

section GaussGroundField

open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall.PushedRefinement

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

namespace GaussGroundField

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable abbrev gaussGroundField (Y : PushedValuationWithFamilies X) : IntermediateField k Ω :=
  adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange

theorem mem_adjoinTuple (L : IntermediateField k Ω) {m : ℕ} (b : Fin m → Ω) (i : Fin m) : b i ∈ adjoinTuple L b :=
  (le_sup_right : adjoin k (Set.range b) ≤ adjoinTuple L b) (subset_adjoin k _ ⟨i, rfl⟩)

theorem gaussVariable_mem_adjoinTuple (Y : PushedValuationWithFamilies X) : Y.u ∈ adjoinTuple K ![Y.u] :=
  (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

theorem adjoinTuple_gaussVariable_le_gaussGroundField (Y : PushedValuationWithFamilies X) : adjoinTuple K ![Y.u] ≤ gaussGroundField Y := by
  have hK : K ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
    (le_sup_left : K ≤ adjoinTuple K a).trans
      (le_sup_left : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)))
  refine le_trans ?_ (le_sup_left : adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤ gaussGroundField Y)
  refine sup_le hK ?_
  rw [adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h := mem_adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.castAdd _ 0)
  rw [Fin.append_left] at h
  exact h

theorem algHom_apply_eq_embedding_of_coe_eq (Y : PushedValuationWithFamilies X) {m : ℕ} {b : Fin m → Ω} (ψ : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (h1 : ∀ x : adjoinTuple K ![Y.u], ψ (IntermediateField.inclusion (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) x) = Y.Q x) :
    ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → ψ f' = Y.Q f := by
  intro f f' e
  have h : f' = IntermediateField.inclusion (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) f :=
    Subtype.ext (by rw [IntermediateField.coe_inclusion]; exact e.symm)
  rw [h, h1]

theorem algHom_apply_eq_tuple_of_coe_eq {m : ℕ} {L : IntermediateField k Ω} {b : Fin m → Ω} (ψ : adjoinTuple L b →ₐ[k] Ω)
    (h2 : ∀ i, ψ ⟨b i, mem_adjoinTuple _ b i⟩ = b i) :
    ∀ i (f' : adjoinTuple L b), (f' : Ω) = b i → ψ f' = b i := by
  intro i f' e
  have h : f' = ⟨b i, mem_adjoinTuple _ b i⟩ := Subtype.ext e
  rw [h, h2]

theorem exists_extension_embedding_fixing_tuple (Y : PushedValuationWithFamilies X) {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hG : IsGaussTuple (normValuation Ω) (gaussGroundField Y).val b r) :
    ∃ Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω,
      (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) ∧
      (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) := by
  have hG1 : IsGaussTuple (normValuation Ω) (adjoinTuple K ![Y.u]).val b r := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono (adjoinTuple_gaussVariable_le_gaussGroundField Y) hG
  have hG2 : IsGaussTuple (normValuation Ω) Y.Q b r :=
    Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_of_forall_mem
      (fun x => (le_sup_right : Y.Q.fieldRange ≤ gaussGroundField Y) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)) hG
  obtain ⟨ψ, h1, h2, -⟩ := PushedFamilies.exists_algHom_extension_of_isGaussTuple (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b)
    (mem_adjoinTuple _ b) le_rfl hr hG1 hG2
  exact ⟨ψ, algHom_apply_eq_embedding_of_coe_eq Y ψ h1, algHom_apply_eq_tuple_of_coe_eq ψ h2⟩

theorem fieldRange_embedding_le_fieldRange_extension (Y : PushedValuationWithFamilies X) {m : ℕ} {b : Fin m → Ω} (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) :
    Y.Q.fieldRange ≤ Qb.fieldRange := by
  intro z hz
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  exact AlgHom.mem_fieldRange.2
    ⟨IntermediateField.inclusion (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) f,
      hQ f _ (IntermediateField.coe_inclusion _ _).symm⟩

theorem fieldRange_extension_eq_adjoinTuple (Y : PushedValuationWithFamilies X) {m : ℕ} {b : Fin m → Ω} (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) :
    Qb.fieldRange = adjoinTuple Y.Q.fieldRange b := by
  refine le_antisymm (MonomialElements.fieldRange_le_adjoinTuple Qb Y.Q hQ hb) ?_
  refine sup_le (fieldRange_embedding_le_fieldRange_extension Y Qb hQ) ?_
  rw [adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact AlgHom.mem_fieldRange.2 ⟨⟨b i, mem_adjoinTuple _ b i⟩, hb i _ rfl⟩

end GaussGroundField

end Desingularization.LogResolution.PushedBall.PushedRefinement

end GaussGroundField

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace GaussGroundField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem mem_of_isAffineModel {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) K A) {x : Ω} (hx : x ∈ A) : x ∈ K :=
  (hA.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩

theorem adjoinTuple_adjoinTuple_gaussVariable_eq (Y : PushedValuationWithFamilies X) {m : ℕ} (b : Fin m → Ω) :
    adjoinTuple (adjoinTuple K ![Y.u]) b = K ⊔ IntermediateField.adjoin k (insert Y.u (Set.range b)) := by
  apply le_antisymm
  · refine sup_le (sup_le le_sup_left ?_) ?_
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact (le_sup_right : IntermediateField.adjoin k (insert Y.u (Set.range b)) ≤ _)
        (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      exact (le_sup_right : IntermediateField.adjoin k (insert Y.u (Set.range b)) ≤ _)
        (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  · refine sup_le ((le_sup_left : K ≤ adjoinTuple K ![Y.u]).trans (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b)) ?_
    rw [adjoin_le_iff]; rintro z (rfl | ⟨i, rfl⟩)
    · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) (gaussVariable_mem_adjoinTuple Y)
    · exact mem_adjoinTuple _ b i

theorem map_comap_val_eq_of_forall_mem {L : IntermediateField k Ω} {B : Subalgebra k Ω} (hB : ∀ x ∈ B, x ∈ L) :
    (B.comap L.val).map L.val = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hB x hx⟩, hx, rfl⟩

theorem isAffineModel_map_extension [CompleteSpace Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (Y : PushedValuationWithFamilies X)
    {b : Fin nA → Ω} (hb1 : ∀ i, ‖b i‖ ≤ 1) (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i)
    (A : Subalgebra k Ω) (hA : IsAffineModel κg (normValuation Ω) K A) (hAR : (X.C₁.R : Set Ω) = centerLocalization (normValuation Ω) A) :
    IsAffineModel Y.pushedGround (normValuation Ω) (adjoinTuple Y.Q.fieldRange b)
      (((A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))).comap (adjoinTuple (adjoinTuple K ![Y.u]) b).val).map Qb) := by
  classical
  set s : Finset Ω := insert Y.u (Finset.univ.image b) with hsdef
  have hs : (s : Set Ω) = insert Y.u (Set.range b) := by simp [s]
  have hu1 : ‖Y.u‖ ≤ 1 := by
    have h := (MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1
    have h2 : ‖Y.u‖₊ ≤ 1 := h ▸ Y.ru_lt.le
    exact_mod_cast h2
  have hs1 : ∀ z ∈ s, normValuation Ω z ≤ 1 := by
    intro z hz
    rw [← Finset.mem_coe, hs] at hz
    show ‖z‖₊ ≤ 1
    rcases hz with rfl | ⟨i, rfl⟩
    · exact_mod_cast hu1
    · exact_mod_cast hb1 i
  have hB₀ := hA.sup_adjoin hw s hs1
  rw [hs] at hB₀
  rw [← adjoinTuple_adjoinTuple_gaussVariable_eq Y b] at hB₀
  have hBL : ∀ x ∈ (A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))), x ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) :=
    fun x hx => (hB₀.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  let T : Subalgebra k Ω :=
    { carrier := {x | ∃ h : x ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b), ‖Qb ⟨x, h⟩‖ ≤ 1}
      mul_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨(adjoinTuple (adjoinTuple K ![Y.u]) b).mul_mem hx hy, ?_⟩
        show ‖Qb (⟨x, hx⟩ * ⟨y, hy⟩)‖ ≤ 1
        rw [map_mul, norm_mul]; exact mul_le_one₀ nx (norm_nonneg _) ny
      add_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨(adjoinTuple (adjoinTuple K ![Y.u]) b).add_mem hx hy, ?_⟩
        show ‖Qb (⟨x, hx⟩ + ⟨y, hy⟩)‖ ≤ 1
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le nx ny)
      algebraMap_mem' := fun c => by
        refine ⟨(adjoinTuple (adjoinTuple K ![Y.u]) b).algebraMap_mem c, ?_⟩
        show ‖Qb (algebraMap k (adjoinTuple (adjoinTuple K ![Y.u]) b) c)‖ ≤ 1
        rw [AlgHom.commutes]
        by_cases hc : c = 0
        · simp [hc]
        · have := hw c hc
          have h2 : ‖algebraMap k Ω c‖₊ = 1 := this
          have h3 : ‖algebraMap k Ω c‖ = 1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
          exact h3.le }
  have hBT : (A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))) ≤ T := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxR : x ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, hAR]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      have hxK : x ∈ K := mem_of_isAffineModel hA hx
      refine ⟨hBL x ((le_sup_left : A ≤ (A ⊔ Algebra.adjoin k (insert Y.u (Set.range b)))) hx), ?_⟩
      rw [hQ (IntermediateField.inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) ⟨x, hxK⟩) _ rfl]
      exact norm_baseAlgHom_le_one Y ⟨x, hxK⟩ (MonomialElements.firstChart_centerRing_le_thirdChart X hxR)
    · rintro z (rfl | ⟨i, rfl⟩)
      · refine ⟨(le_sup_left : adjoinTuple K ![Y.u] ≤ (adjoinTuple (adjoinTuple K ![Y.u]) b)) (gaussVariable_mem_adjoinTuple Y), ?_⟩
        rw [hQ ⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩ _ rfl, Y.Q_u ⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩ rfl]
        exact hu1
      · refine ⟨mem_adjoinTuple _ b i, ?_⟩
        rw [hQb i _ rfl]; exact hb1 i
  have hQB : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) b, (f : Ω) ∈ (A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))) →
      ‖Qb f‖ ≤ 1 := by
    intro f hf
    obtain ⟨_, h⟩ := hBT hf
    exact h
  have hg : movedGround κg Qb = Y.pushedGround :=
    movedGround_congr (fun c hc => (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (X.mem_of_mem_ground c hc))
      (fun c hc => (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b)
        ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) (X.mem_of_mem_ground c hc)))
      (fun f f' _ e => hQ f f' e)
  rw [← fieldRange_extension_eq_adjoinTuple Y Qb hQ hQb, ← hg]
  exact isAffineModel_map Qb hB₀ hQB

end GaussGroundField
end Desingularization.LogResolution.PushedBall.PushedRefinement
