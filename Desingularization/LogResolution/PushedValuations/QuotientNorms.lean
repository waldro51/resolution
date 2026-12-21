module

public import Desingularization.LogResolution.PushedValuations.OneUnitNorms
public import Desingularization.LogResolution.PushedValuations.FlowTranslateTransfer

@[expose] public section

section ExtendedPoint

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace NearUnitEstimates
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem mem_of_mem_localSubalgebra {L : IntermediateField k Ω} (A : FormalFlow L) {x : Ω} (hx : x ∈ A.Sg) : x ∈ L := by
  obtain ⟨_, B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ (A.Sg : Set Ω) := hx
  rw [hS] at hx'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hx'
  have hgL : g ∈ L := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhL : h ∈ L := (hB.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  exact div_mem hgL hhL

theorem mem_centerSubalgebra_of_mem (B : Subalgebra k Ω) {x : Ω} (hx : x ∈ B) : x ∈ centerSubalgebra (normValuation Ω) B := by
  show x ∈ centerLocalization (normValuation Ω) B
  exact ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩

theorem adjoin_image_localSubalgebra {L : IntermediateField k Ω} (A : FormalFlow L) :
    Algebra.adjoin k ((fun f : L => L.val f) '' {f : L | (f : Ω) ∈ A.Sg}) = A.Sg := by
  have h : ((fun f : L => L.val f) '' {f : L | (f : Ω) ∈ A.Sg}) = (A.Sg : Set Ω) := by
    ext x
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hx
      exact ⟨⟨x, mem_of_mem_localSubalgebra A hx⟩, hx, rfl⟩
  rw [h, Algebra.adjoin_eq]

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def liftToAdjoin (Z : GaussExtension Y) (f : K) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨f, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) f.2)⟩

theorem extendedPoint_liftToAdjoin (Z : GaussExtension Y) (f : K) : Z.Qb (liftToAdjoin Z f) = Y.Q (inclusion le_sup_left f) :=
  Z.Qb_Q _ _ rfl

theorem gaussVariable_mem_fieldRange_extendedPoint (Z : GaussExtension Y) : Y.u ∈ Z.Qb.fieldRange := by
  let u' : adjoinTuple K ![Y.u] :=
    ⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩
  let u'' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) u'.2⟩
  exact AlgHom.mem_fieldRange.2 ⟨u'', by rw [Z.Qb_Q u' u'' rfl, Y.Q_u u' rfl]⟩

theorem gaussVars_mem_fieldRange_extendedPoint (Z : GaussExtension Y) (j : Fin Z.m) : Z.b j ∈ Z.Qb.fieldRange := by
  let b' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    ⟨Z.b j, (le_sup_right : adjoin k (Set.range Z.b) ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
      (subset_adjoin k _ ⟨j, rfl⟩)⟩
  exact AlgHom.mem_fieldRange.2 ⟨b', Z.Qb_b j b' rfl⟩

theorem embedding_mem_chart_centerRing [CompleteSpace Ω] (Z : GaussExtension Y) (f : K) (hf : (f : Ω) ∈ X.C₂.R) :
    Y.Q (inclusion le_sup_left f) ∈ Z.R₁.R ∧ (‖(f : Ω)‖ < 1 → ‖Y.Q (inclusion le_sup_left f)‖ < 1) := by
  have h3 : (f : Ω) ∈ X.C₃.R := (X.h₃ true).le.1.1 hf
  refine ⟨?_, fun hlt => ?_⟩
  · rw [← extendedPoint_liftToAdjoin Z f]
    exact (Z.above (liftToAdjoin Z f) h3).1
  · have h := AlmostInvariance.norm_embedding_sub_lt_one_of_mem_thirdChart Y ⟨f, h3⟩ (inclusion le_sup_left f) rfl
    have h1 := IsUltrametricDist.norm_add_le_max (Y.Q (inclusion le_sup_left f) - (f : Ω)) (f : Ω)
    rw [sub_add_cancel] at h1
    exact h1.trans_lt (max_lt h hlt)

theorem embedding_isMonomial_chart [CompleteSpace Ω] (Z : GaussExtension Y) (f : K) (hf : X.C₂.IsMonomial (f : Ω)) :
    Z.R₁.IsMonomial (Y.Q (inclusion le_sup_left f)) ∧ ‖Y.Q (inclusion le_sup_left f)‖ = ‖(f : Ω)‖ := by
  refine ⟨?_, AlmostInvariance.norm_embedding_eq_of_isMonomial_secondChart Y _ hf⟩
  obtain ⟨e, he, he1, c, hfe⟩ := hf
  have heK : e ∈ K := MonomialElements.mem_of_mem_centerRing X.C₂ he
  have hxK : ∀ i, X.C₂.x i ∈ K := fun i => MonomialElements.mem_of_mem_centerRing X.C₂ (X.C₂.x_mem i).1
  let E : K := ⟨e, heK⟩
  let Xi : Fin X.C₂.r → K := fun i => ⟨X.C₂.x i, hxK i⟩
  have hcoe : ((E * ∏ i, Xi i ^ c i : K) : Ω) = e * ∏ i, X.C₂.x i ^ c i := by
    have h := map_mul K.val E (∏ i, Xi i ^ c i)
    rw [map_prod] at h
    simp only [map_zpow₀] at h
    exact h
  have hF : f = E * ∏ i, Xi i ^ c i := Subtype.ext (hfe.trans hcoe.symm)
  rw [hF]
  simp only [map_mul, map_prod, map_zpow₀]
  refine MonomialElements.isMonomial_mul _ ?_ (MonomialElements.isMonomial_prod _ _ _ fun i _ => MonomialElements.isMonomial_zpow _ ?_ _)
  · have hE := (Z.above (liftToAdjoin Z E) ((X.h₃ true).le.1.1 he)).2.2
      (MonomialElements.isMonomial_of_nnnorm_eq_one X.C₃ ((X.h₃ true).le.1.1 he) he1)
    rwa [extendedPoint_liftToAdjoin] at hE
  · have hX := (Z.above (liftToAdjoin Z (Xi i)) ((X.h₃ true).le.1.1 (X.C₂.x_mem i).1)).2.2
      (MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (MonomialElements.isMonomial_monomialCoords X.C₂ i))
    rwa [extendedPoint_liftToAdjoin] at hX

end NearUnitEstimates
end Desingularization.LogResolution.PushedBall.PushedRefinement

end ExtendedPoint

section QuotientNorms

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace NearUnitEstimates
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨e, he, he1, c, rfl⟩ := hf
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hE1 : ‖(e : Ω)‖ = 1 := by
    have : ‖e‖₊ = 1 := he1
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at hE1
    exact zero_ne_one hE1
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (hx0 i)))

theorem nnnorm_mul_div_le_of_nnnorm_le {c'' a b pa pb : Ω} (ρ : ℝ≥0) (hc : ‖c''‖ ≤ 1) (ha : ‖pa‖ = ‖a‖) (hb : ‖pb‖ = ‖b‖) (hb0 : b ≠ 0)
    (h : ‖a‖₊ ≤ ‖b‖₊ * ρ) : ‖c'' * pa / pb‖₊ ≤ ρ := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have h' : ‖a‖ ≤ ‖b‖ * ρ := by exact_mod_cast h
  rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, norm_mul, ha, hb, div_le_iff₀ hb']
  calc ‖c''‖ * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖a‖ := one_mul _
    _ ≤ ‖b‖ * ρ := h'
    _ = (ρ : ℝ) * ‖b‖ := mul_comm _ _

theorem norm_mul_div_eq_of_norm_eq_of_denom_ne_zero {c'' pq pz : Ω} (h : ‖pq‖ = ‖pz‖) (hz : pz ≠ 0) : ‖c'' * pq / pz‖ = ‖c''‖ := by
  rw [norm_div, norm_mul, h, mul_div_assoc, div_self (norm_ne_zero_iff.2 hz), mul_one]

theorem norm_div_sub_div_lt_one_of_near {z q pz pq : Ω} (hz : z ≠ 0) (hq : ‖q‖ = ‖z‖) (h0 : ‖pz - z‖ < ‖z‖) (h1 : ‖pq - q‖ < ‖q‖) :
    ‖pq / pz - q / z‖ < 1 := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    exact hz (norm_eq_zero.1 hq.symm)
  have hr0 := norm_div_sub_one_lt_one_of_norm_sub_lt hz h0
  have hr1 := norm_div_sub_one_lt_one_of_norm_sub_lt hq0 h1
  have hpz : pz ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg] at h0
    exact lt_irrefl _ h0
  have e : pq / pz - q / z = (q / z) * ((pq / q) * (pz / z)⁻¹ - 1) := by field_simp
  rw [e, norm_mul, norm_div, hq, div_self (norm_ne_zero_iff.2 hz), one_mul]
  exact norm_mul_sub_one_lt_one hr1 (norm_inv_sub_one_lt_one hr0)

theorem norm_mul_div_sub_eq_one_of_near {c'' s z q pz pq : Ω} (hz : z ≠ 0) (hq : ‖q‖ = ‖z‖) (h0 : ‖pz - z‖ < ‖z‖) (h1 : ‖pq - q‖ < ‖q‖)
    (hc : ‖c''‖ = 1) (hs : ‖c'' - s * z / q‖ = 1) : ‖c'' * pq / pz - s‖ = 1 := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    exact hz (norm_eq_zero.1 hq.symm)
  have hd := norm_div_sub_div_lt_one_of_near hz hq h0 h1
  have e : c'' * pq / pz - s = (q / z) * (c'' - s * z / q) + c'' * (pq / pz - q / z) := by
    field_simp
    ring
  have n1 : ‖(q / z) * (c'' - s * z / q)‖ = 1 := by
    rw [norm_mul, norm_div, hq, div_self (norm_ne_zero_iff.2 hz), one_mul, hs]
  have n2 : ‖c'' * (pq / pz - q / z)‖ < 1 := by
    rw [norm_mul, hc, one_mul]
    exact hd
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [n1]; exact (ne_of_lt n2).symm), n1]
  exact max_eq_left n2.le

theorem norm_mul_div_eq_of_norm_eq_of_num_ne_zero {s z q : Ω} (hz : z ≠ 0) (hq : ‖q‖ = ‖z‖) : ‖s * z / q‖ = ‖s‖ := by
  rw [norm_div, norm_mul, hq, mul_div_assoc, div_self (norm_ne_zero_iff.2 hz), mul_one]

end NearUnitEstimates
end Desingularization.LogResolution.PushedBall.PushedRefinement

end QuotientNorms
