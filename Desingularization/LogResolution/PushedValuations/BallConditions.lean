module

public import Desingularization.LogResolution.StableChartRefinement.MonomialUnitBall
public import Desingularization.LogResolution.PushedValuations.AlmostInvariantElements
public import Desingularization.LogResolution.PushedValuations.FlowTranslateTransfer
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.MovedGroundAffineModel

@[expose] public section

section OneUnitNorms

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace NearUnitEstimates
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_le_one_of_norm_sub_one_lt {x : Ω} (hx : ‖x - 1‖ < 1) : ‖x‖ ≤ 1 := by
  have h := IsUltrametricDist.norm_add_le_max (x - 1) 1
  rw [sub_add_cancel, norm_one] at h
  exact h.trans (max_le hx.le le_rfl)

theorem norm_eq_one_of_norm_sub_one_lt {x : Ω} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := AlmostInvariance.norm_eq_of_norm_sub_lt (x := (1 : Ω)) (y := x) (by rw [norm_one]; exact hx)
  rw [this, norm_one]

theorem ne_zero_of_norm_sub_one_lt {x : Ω} (hx : ‖x - 1‖ < 1) : x ≠ 0 := by
  intro h
  have := norm_eq_one_of_norm_sub_one_lt hx
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem norm_mul_sub_one_lt_one {x y : Ω} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rw [norm_mul]
  calc ‖x‖ * ‖y - 1‖ ≤ 1 * ‖y - 1‖ :=
        mul_le_mul_of_nonneg_right (norm_le_one_of_norm_sub_one_lt hx) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hy

theorem norm_inv_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ < 1 := by
  have h0 := ne_zero_of_norm_sub_one_lt hx
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, norm_eq_one_of_norm_sub_one_lt hx, inv_one, mul_one]
  exact hx

theorem norm_one_sub_one_lt_one : ‖(1 : Ω) - 1‖ < 1 := by rw [sub_self, norm_zero]; exact zero_lt_one

theorem norm_pow_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ < 1 := by
  induction n with
  | zero => rw [pow_zero]; exact norm_one_sub_one_lt_one
  | succ n ih => rw [pow_succ]; exact norm_mul_sub_one_lt_one ih hx

theorem norm_prod_sub_one_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i - 1‖ < 1) : ‖(∏ i ∈ s, f i) - 1‖ < 1 :=
  Finset.prod_induction f (fun y => ‖y - 1‖ < 1) (fun _ _ => norm_mul_sub_one_lt_one) norm_one_sub_one_lt_one h

theorem norm_div_sub_one_lt_one_of_norm_sub_lt {y x : Ω} (hx : x ≠ 0) (h : ‖y - x‖ < ‖x‖) : ‖y / x - 1‖ < 1 := by
  rw [div_sub_one hx, norm_div]
  exact (div_lt_one (norm_pos_iff.2 hx)).2 h

theorem norm_sub_lt_norm_of_eq_mul {y x r : Ω} (hx : x ≠ 0) (hy : y = x * r) (hr : ‖r - 1‖ < 1) : ‖y - x‖ < ‖x‖ := by
  have e : y - x = x * (r - 1) := by rw [hy]; ring
  rw [e, norm_mul]
  calc ‖x‖ * ‖r - 1‖ < ‖x‖ * 1 := mul_lt_mul_of_pos_left hr (norm_pos_iff.2 hx)
    _ = ‖x‖ := mul_one _

theorem norm_sub_lt_of_isInUnitBall_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {π : C.R →ₐ[k] Ω}
    (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (f : C.R) (hf : C.IsMonomial (f : Ω)) : ‖π f - f‖ < ‖(f : Ω)‖ := by
  obtain ⟨e, he, hw, a, hga⟩ := hf
  let pos : Fin C.r → ℕ := fun i => (a i).toNat
  let neg : Fin C.r → ℕ := fun i => (-a i).toNat
  let X : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩
  let E : C.R := ⟨e, he⟩
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hE1 : ‖(e : Ω)‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at hE1
    exact zero_ne_one hE1
  have hkey : (f : Ω) * ∏ i, C.x i ^ neg i = e * ∏ i, C.x i ^ pos i := by
    rw [hga, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    have := Int.toNat_sub_toNat_neg (a i)
    simp only [pos, neg]
    omega
  have hkeyR : f * ∏ i, X i ^ neg i = E * ∏ i, X i ^ pos i := by
    apply Subtype.ext
    push_cast
    exact hkey
  have hπk := congrArg π hkeyR
  simp only [map_mul, map_prod, map_pow] at hπk
  obtain ⟨r, hr, hrn⟩ : ∃ r : Fin C.r → Ω, (∀ i, π (X i) = C.x i * r i) ∧ ∀ i, ‖r i - 1‖ < 1 :=
    ⟨fun i => π (X i) / C.x i, fun i => by rw [mul_div_cancel₀ _ (hx0 i)],
      fun i => norm_div_sub_one_lt_one_of_norm_sub_lt (hx0 i) (RingFormIffBallForm.norm_sub_lt_and_norm_eq_of_isInUnitBall C hπ i (X i) rfl).1⟩
  obtain ⟨rE, hrE, hrEn⟩ : ∃ rE : Ω, π E = e * rE ∧ ‖rE - 1‖ < 1 := by
    refine ⟨π E / e, by rw [mul_div_cancel₀ _ he0], norm_div_sub_one_lt_one_of_norm_sub_lt he0 ?_⟩
    have h1 : ‖π E - E‖₊ < 1 := by
      obtain ⟨θ, hθ, hb⟩ := hπ.1
      exact lt_of_le_of_lt (hb E) hθ
    rw [hE1]
    exact_mod_cast h1
  simp only [hr, hrE, mul_pow, Finset.prod_mul_distrib] at hπk
  set P := ∏ i, C.x i ^ neg i
  set Pp := ∏ i, C.x i ^ pos i
  set Rn := ∏ i, r i ^ neg i
  set Rp := ∏ i, r i ^ pos i
  have hRn : ‖Rn - 1‖ < 1 := norm_prod_sub_one_lt_one _ _ (fun i _ => norm_pow_sub_one_lt_one (hrn i) _)
  have hRp : ‖Rp - 1‖ < 1 := norm_prod_sub_one_lt_one _ _ (fun i _ => norm_pow_sub_one_lt_one (hrn i) _)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hx0 i))
  have h2 : π f * Rn * P = rE * Rp * f * P := by linear_combination hπk - rE * Rp * hkey
  have h3 : π f * Rn = rE * Rp * f := mul_right_cancel₀ hP h2
  have hRn0 := ne_zero_of_norm_sub_one_lt hRn
  have hf0 : (f : Ω) ≠ 0 := by
    rw [hga]
    exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (hx0 i)))
  refine norm_sub_lt_norm_of_eq_mul hf0 (r := rE * Rp * Rn⁻¹) ?_ (norm_mul_sub_one_lt_one (norm_mul_sub_one_lt_one hrEn hRp) (norm_inv_sub_one_lt_one hRn))
  field_simp
  linear_combination h3

end NearUnitEstimates
end Desingularization.LogResolution.PushedBall.PushedRefinement

end OneUnitNorms

section QuotientNorms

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

end QuotientNorms

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedRefinement.NearUnitEstimates
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ballConditions_of_flowTranslateTransfer (hT : FlowTranslateTransfer k Ω true) (hF : FlowTranslateTransfer k Ω false) (hRB : RingFormIffBallForm k Ω) : BallConditionsOfLooseTranslation k Ω := by
  classical
  intro κg _ _ _ hBig K p N n nA a FF ℓA X Y Z i A z hlet hB₀ hzm hzρ hνA hzν A₁ hA₁co hA₁Sg hA₁τ hA₁R hA₀ hu hb
    z₁ hz₁b hz₁n hz₁m hα hβ R₀ hC₂R₀ hC₂m hR₀z₁ hBack A' hExt hA'Sg hA'R zR hzR
  have hzC₂ : ((z : K) : Ω) ∈ X.C₂.R := by
    obtain ⟨zν, hzν'⟩ := hzν
    rw [← hzν']
    exact mul_mem (show ((zν : K) : Ω) ∈ X.C₂.R from zν.2) (show ((X.νA : K) : Ω) ∈ X.C₂.R from X.νA.2)
  have hZsSg : insert Y.u (Set.range Z.b) ⊆ (A'.Sg : Set Ω) := by
    intro y hy
    rw [hA'Sg]
    exact NearUnitEstimates.mem_centerSubalgebra_of_mem _ ((le_sup_right : Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ A.Sg ⊔ _) (Algebra.subset_adjoin hy))
  have hR0c : ∀ (f g : K) (f' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (e : ℕ), (g : Ω) = A.coeff e f → (f' : Ω) = K.val f →
      A'.coeff e f' = K.val g := by
    intro f g f' e hg hf'
    have : f' = inclusion (le_sup_left.trans le_sup_left) f := Subtype.ext hf'
    rw [this, hExt.2.1 f e, ← hg]; rfl
  have hR0d : (A'.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : K => K.val f) '' {f | (f : Ω) ∈ A.Sg}) ⊔
      Algebra.adjoin k (insert Y.u (Set.range Z.b))) := by
    rw [hA'Sg, adjoin_image_localSubalgebra A]
  have h0T := hT κg hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ R₀ K.val (insert Y.u (Set.range Z.b)) A'
    (fun f hf => ⟨hC₂R₀ hf, id⟩) (fun f hf => ⟨hC₂m _ hf, rfl⟩) hR0c hR0d hExt.2.2 hA'R (hZsSg.trans hA'R)
  have h0F := hF κg hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ R₀ K.val (insert Y.u (Set.range Z.b)) A'
    (fun f hf => ⟨hC₂R₀ hf, id⟩) (fun f hf => ⟨hC₂m _ hf, rfl⟩) hR0c hR0d hExt.2.2 hA'R (hZsSg.trans hA'R)
  have hZsR₁ : insert Y.u (Set.range Z.b) ⊆ (Z.R₁.R : Set Ω) :=
    Set.insert_subset_iff.2 ⟨hu, by rintro _ ⟨j, rfl⟩; exact hb j⟩
  have hR1e : ∀ f' : Z.Qb.fieldRange, (f' : Ω) ∈ insert Y.u (Set.range Z.b) → A₁.τ f' = PowerSeries.C f' :=
    fun f' hf' => hA₁τ f' hf'
  have h1T := hT κg hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ Z.R₁
    (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))) (insert Y.u (Set.range Z.b)) A₁
    (fun f hf => embedding_mem_chart_centerRing Z f hf) (fun f hf => (embedding_isMonomial_chart Z f hf).symm.symm) hA₁co hA₁Sg hR1e hA₁R hZsR₁
  have h1F := hF κg hBig X i A z hlet hB₀ hzm hzρ hνA hzν _ Z.R₁
    (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))) (insert Y.u (Set.range Z.b)) A₁
    (fun f hf => embedding_mem_chart_centerRing Z f hf) (fun f hf => (embedding_isMonomial_chart Z f hf).symm.symm) hA₁co hA₁Sg hR1e hA₁R hZsR₁
  simp only [↓reduceIte, Bool.false_eq_true] at h0T h1T h0F h1F
  have hz₁R₁ : z₁ ∈ Z.R₁.R := by obtain ⟨j, rfl⟩ := hz₁b; exact hb j
  have hz₁0 : z₁ ≠ 0 := ne_zero_of_isMonomial _ hz₁m
  have hz₁lt : ‖z₁‖ < 1 := by
    have : ‖z₁‖₊ < 1 := lt_of_le_of_lt hz₁n hzρ
    exact_mod_cast this
  have hZ1 : ∀ y ∈ insert Y.u (Set.range Z.b), ∃ f : Z.Qb.fieldRange, (f : Ω) = y ∧ A₁.τ f = PowerSeries.C f ∧
      y ∈ Z.R₁.R := by
    intro y hy
    rcases hy with rfl | ⟨j, rfl⟩
    · exact ⟨⟨_, gaussVariable_mem_fieldRange_extendedPoint Z⟩, rfl, hA₁τ _ (Or.inl rfl), hu⟩
    · exact ⟨⟨_, gaussVars_mem_fieldRange_extendedPoint Z j⟩, rfl, hA₁τ _ (Or.inr ⟨j, rfl⟩), hb j⟩
  have hA₁G : A₁.IsAffineOver Y.pushedGround := by
    obtain ⟨B₀, hB₀a, hSgB₀, hB₀D⟩ := hB₀
    have hKL : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
    have hu' : Y.u ∈ adjoinTuple K ![Y.u] :=
      (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)
    have hSL : insert Y.u (Set.range Z.b) ⊆ (adjoinTuple (adjoinTuple K ![Y.u]) Z.b : Set Ω) := by
      rintro y (rfl | ⟨j, rfl⟩)
      · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) hu'
      · exact (le_sup_right : adjoin k (Set.range Z.b) ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (subset_adjoin k _ ⟨j, rfl⟩)
    have hfix : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ insert Y.u (Set.range Z.b) → Z.Qb f = f := by
      intro f hf
      rcases hf with hf | ⟨j, hj⟩
      · rw [Z.Qb_Q ⟨Y.u, hu'⟩ f hf.symm, Y.Q_u ⟨Y.u, hu'⟩ rfl, hf]
      · rw [Z.Qb_b j f hj.symm, hj]
    have hS1 : ∀ s ∈ insert Y.u (Set.range Z.b), normValuation Ω s ≤ 1 := by
      rintro s (rfl | ⟨j, rfl⟩)
      · exact (Y.nnnorm_gaussVariable.trans_lt Y.ru_lt).le
      · exact ((Z.gauss.1 j).trans_lt (Z.r_mem j).2).le
    have hB₀2 : ∀ f : K, (f : Ω) ∈ B₀ → (f : Ω) ∈ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 (hB₀D.1 hf)
    have hbd : ∀ f : K, (f : Ω) ∈ B₀ → normValuation Ω (Y.Q (inclusion le_sup_left f)) ≤ 1 :=
      fun f hf => Z.R₁.valuation_le_one (embedding_mem_chart_centerRing Z f (hB₀2 f hf)).1
    have hunit : ∀ f : K, (f : Ω) ∈ B₀ → normValuation Ω (f : Ω) = 1 → normValuation Ω (Y.Q (inclusion le_sup_left f)) = 1 := by
      intro f hf h1
      have h3 : (f : Ω) ∈ X.C₃.R := (X.h₃ true).le.1.1 (hB₀2 f hf)
      have hs := AlmostInvariance.norm_embedding_sub_lt_one_of_mem_thirdChart Y ⟨f, h3⟩ (inclusion le_sup_left f) rfl
      have hn1 : ‖(f : Ω)‖ = 1 := by
        have : ‖(f : Ω)‖₊ = 1 := h1
        rw [← coe_nnnorm, this, NNReal.coe_one]
      have hn : ‖Y.Q (inclusion le_sup_left f)‖ = ‖(f : Ω)‖ :=
        AlmostInvariance.norm_eq_of_norm_sub_lt (by rw [hn1]; exact hs)
      have : ‖Y.Q (inclusion le_sup_left f)‖₊ = 1 := by
        rw [← NNReal.coe_inj, coe_nnnorm, hn, hn1, NNReal.coe_one]
      exact this
    obtain ⟨B, hBa, hBe⟩ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.exists_isAffineModel_movedGround_centerLocalization hKL (Y.Q.comp (inclusion le_sup_left)) Z.Qb
      (fun f => Z.Qb_Q (inclusion le_sup_left f) (inclusion hKL f) rfl) hSL hfix hS1 hBig.normValuation_algebraMap_eq_one
      (fun x hx => hB₀a.le_toSubalgebra hx) (Z.isAffineModel_adjoinTuple hB₀a) hbd hunit A.Sg hSgB₀ A₁.Sg hA₁Sg
    rw [Z.movedGround_extendedPoint] at hBa
    exact ⟨B, hBa, hBe⟩
  obtain ⟨hRBα, -, hRBβ⟩ := hRB Y.pushedGround hBig Z.Qb.fieldRange A₁ Z.R₁ ⟨z₁, hz₁R₁⟩ (insert Y.u (Set.range Z.b)) hA₁G hA₁R hz₁0
    hz₁lt hz₁m hA₀ hZ1
  have hz0 : ((z : K) : Ω) ≠ 0 := ne_zero_of_isMonomial _ hzm
  have hzRm : R₀.IsMonomial (zR : Ω) := by rw [hzR]; exact hR₀z₁
  have hzRZ : (zR : Ω) ∈ insert Y.u (Set.range Z.b) := by rw [hzR]; exact Set.mem_insert_of_mem _ hz₁b
  have hQz := embedding_mem_chart_centerRing Z z hzC₂
  have hQzm := embedding_isMonomial_chart Z z hzm
  obtain ⟨ez, hez⟩ : ∃ ez : R₀.R, (ez : Ω) = K.val z := ⟨⟨_, hC₂R₀ hzC₂⟩, rfl⟩
  have hezm : R₀.IsMonomial (ez : Ω) := by rw [hez]; exact hC₂m _ hzm
  obtain ⟨qz, hqz⟩ : ∃ qz : Z.R₁.R, (qz : Ω) = (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))) z :=
    ⟨⟨_, hQz.1⟩, rfl⟩
  have hqzm : Z.R₁.IsMonomial (qz : Ω) := by rw [hqz]; exact hQzm.1
  have pt : ∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧ π₁ ⟨z₁, hz₁R₁⟩ = π zR ∧
      (∀ c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneVariableTranslate X i c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsOneVariableTranslate X i c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁')) ∧
      ‖π ez‖ = ‖((z : K) : Ω)‖ ∧ ‖π zR‖ = ‖z₁‖ ∧ ‖π₁ qz‖ = ‖((z : K) : Ω)‖ ∧ π ez ≠ 0 ∧
      ‖π ez - ((z : K) : Ω)‖ < ‖((z : K) : Ω)‖ ∧
      ‖π₁ qz - Y.Q (inclusion le_sup_left z)‖ < ‖Y.Q (inclusion le_sup_left z)‖ := by
    intro π hπ
    obtain ⟨π₁, hπ₁, hag, hcmp⟩ := hBack π hπ
    have hnz : ‖π ez‖ = ‖((z : K) : Ω)‖ := by rw [RingFormIffBallForm.norm_apply_eq_of_isMonomial_of_isInUnitBall R₀ hπ ez hezm, hez]; rfl
    have hnzR : ‖π zR‖ = ‖z₁‖ := by rw [RingFormIffBallForm.norm_apply_eq_of_isMonomial_of_isInUnitBall R₀ hπ zR hzRm, hzR]
    have hnq : ‖π₁ qz‖ = ‖((z : K) : Ω)‖ := by
      rw [RingFormIffBallForm.norm_apply_eq_of_isMonomial_of_isInUnitBall Z.R₁ hπ₁ qz hqzm, hqz]; exact hQzm.2
    have hpz0 : π ez ≠ 0 := by intro h; rw [h, norm_zero] at hnz; exact hz0 (norm_eq_zero.1 hnz.symm)
    have h0 : ‖π ez - ((z : K) : Ω)‖ < ‖((z : K) : Ω)‖ := by
      have := norm_sub_lt_of_isInUnitBall_isMonomial R₀ hπ ez hezm; rw [hez] at this; exact this
    have h1 : ‖π₁ qz - Y.Q (inclusion le_sup_left z)‖ < ‖Y.Q (inclusion le_sup_left z)‖ := by
      have := norm_sub_lt_of_isInUnitBall_isMonomial Z.R₁ hπ₁ qz hqzm; rw [hqz] at this; exact this
    exact ⟨π₁, hπ₁, hag zR ⟨z₁, hz₁R₁⟩ hzRZ hzR, hcmp, hnz, hnzR, hnq, hpz0, h0, h1⟩
  refine ⟨fun π hπ c'' hc'' => ?_, fun hcap => ?_⟩
  · obtain ⟨π₁, hπ₁, hag1, hcmp, hnz, hnzR, hnq, hpz0, -, -⟩ := pt π hπ
    have hcρ : ‖c'' * π zR / π ez‖₊ ≤ X.ρA := nnnorm_mul_div_le_of_nnnorm_le X.ρA hc''.le hnzR hnz hz0 hz₁n
    have hc' : ‖c'' * π₁ qz / π ez‖ < 1 := by rw [norm_mul_div_eq_of_norm_eq_of_denom_ne_zero (hnq.trans hnz.symm) hpz0]; exact hc''
    obtain ⟨π₁', hπ₁', hmv₁⟩ := hRBα hα π₁ hπ₁ _ hc'
    have hax₁ := h1T ⟨z₁, hz₁R₁⟩ qz π₁ π₁' (c'' * π zR / π ez) (c'' * π₁ qz / π ez) hqz hπ₁ hπ₁' hcρ
      (by rw [hag1]; ring) hmv₁
    obtain ⟨π', hπ', hax₀⟩ := (hcmp _ hcρ).2 ⟨π₁', hπ₁', hax₁⟩
    exact ⟨π', hπ', h0F zR ez π π' _ c'' hez hπ hπ' hcρ (by field_simp) hax₀⟩
  · obtain ⟨S₁, hS₁1, hS₁⟩ := (hRBβ hα).1 (hβ hcap)
    refine ⟨S₁.image (fun s => s * ((z : K) : Ω) / Y.Q (inclusion le_sup_left z)), ?_, ?_⟩
    · intro s hs
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hs
      rw [norm_mul_div_eq_of_norm_eq_of_num_ne_zero hz0 hQzm.2]; exact hS₁1 s₁ hs₁
    · rintro π hπ c'' hc1 havoid ⟨π', hπ', hmv⟩
      obtain ⟨π₁, hπ₁, hag1, hcmp, hnz, hnzR, hnq, hpz0, h0, h1⟩ := pt π hπ
      have hcρ : ‖c'' * π zR / π ez‖₊ ≤ X.ρA := nnnorm_mul_div_le_of_nnnorm_le X.ρA hc1.le hnzR hnz hz0 hz₁n
      have hax₀ := h0T zR ez π π' _ c'' hez hπ hπ' hcρ (by field_simp) hmv
      obtain ⟨π₁', hπ₁', hax₁⟩ := (hcmp _ hcρ).1 ⟨π', hπ', hax₀⟩
      have hmv₁ := h1F ⟨z₁, hz₁R₁⟩ qz π₁ π₁' (c'' * π zR / π ez) (c'' * π₁ qz / π ez) hqz hπ₁ hπ₁' hcρ
        (by rw [hag1]; ring) hax₁
      refine hS₁ π₁ hπ₁ _ ?_ ?_ ⟨π₁', hπ₁', hmv₁⟩
      · rw [norm_mul_div_eq_of_norm_eq_of_denom_ne_zero (hnq.trans hnz.symm) hpz0]; exact hc1
      · intro s hs
        exact norm_mul_div_sub_eq_one_of_near hz0 hQzm.2 h0 h1 hc1 (havoid _ (Finset.mem_image_of_mem _ hs))

end Desingularization.LogResolution.PushedBall.PushedRefinement
