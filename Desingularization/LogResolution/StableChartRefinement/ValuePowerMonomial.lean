module

public import Desingularization.LogResolution.StableChartRefinement.PushedChartConditions
public import Desingularization.LogResolution.StableChartRefinement.ProductChartHenselization
public import Desingularization.LogResolution.StableChartRefinement.ProductChartExistence

@[expose] public section

section PushDownRatRankLe

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mem_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) : ∀ f ∈ C.R, f ∈ L :=
  fun _ hf => C.mem_of_mem_centerRing hf

theorem exists_normValuation_eq_of_mem_closure {L : IntermediateField k Ω} {z : Ω} (hz : z ∈ closure (L.toSubfield : Set Ω)) (h0 : z ≠ 0) :
    ∃ y ∈ L, y ≠ 0 ∧ normValuation Ω y = normValuation Ω z := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hz ‖z‖ (norm_pos_iff.2 h0)
  rw [dist_eq_norm, norm_sub_rev] at hd
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hd)
  rw [sub_add_cancel, max_eq_right hd.le] at this
  exact ⟨y, hy, fun h => by rw [h, norm_zero] at this; exact h0 (norm_eq_zero.1 this.symm),
    NNReal.eq this⟩

theorem monomialValuesSpan_of_isSpecialisationAt (Z : GaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (hZ : StandingAssumptions Z) {A₂ : Subalgebra k Ω}
    {C₂' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {A₂' : Subalgebra k Ω} (hA₂ : IsAffineModel κg (normValuation Ω) K A₂)
    (hC₂ : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂) (hP : IsProductChart Z A₂ C₂' A₂') {c} {ϑ} (hT : IsSpecialisationAt Z j c ϑ) :
    MonomialValuesSpan (normValuation Ω) ϑ.fieldRange C₂'.x := by
  obtain ⟨hB, hc, hΩ, hk, -⟩ := hZ
  have := hΩ; have := hk; have := hc
  obtain ⟨q, _, _, hk'⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hHenselValues : HenselianFunctionValuesMemHenselization k Ω := henselianFunctionValuesMemHenselization hB.normValuation_algebraMap_eq_one
  obtain ⟨hAff, -, -⟩ := isAffineModel_adjoinVars hB Z
  have hA : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ adjoinVars Z → f ≠ 0 →
      ∃ y ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b, y ≠ 0 ∧ normValuation Ω y = normValuation Ω (ϑ f) := by
    intro f hf h0
    have h := mapsIntoHenselizationOfProductChart_of_henselianFunctionValues hHenselValues Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hT f hf
    unfold localHenselization at h
    rw [Desingularization.LogResolution.ThickLocalUniformization.henselValues.localHenselizationOver_eq] at h
    refine exists_normValuation_eq_of_mem_closure (Desingularization.LogResolution.ThickLocalUniformization.henselValues.henselValues_subset_closure (Desingularization.LogResolution.ThickLocalUniformization.henselValues.isValuationLocal_centerSubring _ (fun _ => rfl) C₂'.R
      fun x hx => by exact_mod_cast C₂'.valuation_le_one hx).le _ (fun x hx => ?_) h) ((map_ne_zero ϑ).2 h0)
    obtain ⟨g, hg, h, hh, -, rfl⟩ := (Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_centerSubring_iff _ _ x).1 hx
    exact div_mem (C₂'.mem_of_mem_centerRing hg) (C₂'.mem_of_mem_centerRing hh)
  intro z hz h0
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  obtain ⟨g, hg, h, hh, hgh⟩ := (hAff.2.2 (y : Ω)).1 y.2
  have hy : y = ⟨g, hAff.le_toSubalgebra hg⟩ / ⟨h, hAff.le_toSubalgebra hh⟩ := Subtype.ext (by rw [hgh]; rfl)
  have hy0 : y ≠ 0 := (map_ne_zero ϑ).1 h0
  rw [hy] at hy0
  obtain ⟨hg0, hh0⟩ := div_ne_zero_iff.1 hy0
  obtain ⟨g', hg', hg0', eg⟩ := hA _ hg hg0
  obtain ⟨h', hh', hh0', eh⟩ := hA _ hh hh0
  obtain ⟨m, hm, α, hα⟩ := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk' C₂' (g' / h') (div_mem hg' hh') (div_ne_zero hg0' hh0')
  exact ⟨m, hm, α, by rw [← hα, hy, map_div₀, map_div₀, map_div₀, eg, eh]⟩

theorem pushDown_ratRank_le_ratRank : PushedRatRankLeRatRank (X := X) (Y := Y) := by
  intro Z j hj hZ A₂ C₂' A₂' hC2 c ϑ hT
  have hS := monomialValuesSpan_of_isSpecialisationAt Z j hj hZ hC2.1 hC2.2.1 hC2.2.2.1 hT
  rw [← C₂'.r_eq]
  exact csSup_le' fun m ⟨y, hy⟩ => le_of_monomialValuesSpan C₂'.valIndep.1 hS y hy

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end PushDownRatRankLe

section PushDownRatRankBounds

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem pushDown_ratRank_lowerBound : PushedRatRankLowerBound (X := X) (Y := Y) := by
  intro Z j hj hZ H₀ hG
  obtain ⟨hB, hc, hΩ, hk, -⟩ := id hZ
  have := hΩ; have := hk
  obtain ⟨A₂, hA₂, hC₂⟩ := X.secondChart_isCenterOfFiniteType
  obtain ⟨C₂', A₂', hP⟩ := productChartExists Z hB hc hΩ hk A₂ hA₂ hC₂
  have hx : ∀ i, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = Z.R₁.x i := fun i =>
    AlgHom.mem_fieldRange.1 (mem_of_mem_centerRing Z.R₁ _ (Z.R₁.x_mem i).1)
  choose f hf using hx
  refine ⟨H₀ ∪ Finset.univ.image f, fun c ϑ hT hK => ?_⟩
  have hnorm : ∀ i, normValuation Ω (ϑ (f i)) = normValuation Ω (Z.R₁.x i) := by
    intro i
    have := hK (f i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [← hf i]; exact NNReal.eq (by simpa using this)
  have hb : BddAbove {m | ∃ x : Fin m → ϑ.fieldRange, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) x} :=
    ⟨_, fun m ⟨y, hy⟩ => Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.le_of_monomialValuesSpan C₂'.valIndep.1 (monomialValuesSpan_of_isSpecialisationAt Z j hj hZ hA₂ hC₂ hP hT) y hy⟩
  unfold Desingularization.rationalRank
  apply le_csSup hb
  refine ⟨fun i => ⟨ϑ (f i), AlgHom.mem_fieldRange.2 ⟨f i, rfl⟩⟩, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff _).2 ⟨?_, ?_⟩⟩
  · intro i h0
    have h1 := hnorm i
    simp only at h0
    rw [h0, map_zero] at h1
    exact Z.R₁.valIndep.1 i ((map_eq_zero _).1 h1.symm)
  · intro e he
    apply Z.R₁.valIndep.2 e
    simpa [hnorm] using he

theorem pushDown_ratRank_eq_of_ratRankAdjoinLe (hU2 : RatRankAdjoinLe (X := X) (Y := Y)) : PushedRatRankEq (X := X) (Y := Y) := by
  intro Z j hj hZ A₂ C₂' A₂' hC2 H₀ hG
  obtain ⟨H, hH⟩ := pushDown_ratRank_lowerBound Z j hj hZ H₀ hG
  refine ⟨H, fun c ϑ hT hK => le_antisymm ?_ (hH c ϑ hT hK)⟩
  exact (pushDown_ratRank_le_ratRank Z j hj hZ A₂ C₂' A₂' hC2 c ϑ hT).trans (hU2 Z hZ)

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end PushDownRatRankBounds

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem norm_embedding_eq_norm_thirdChart_coord [CompleteSpace Ω] [IsAlgClosed Ω] (Y : PushedValuationWithFamilies X) (j : Fin X.C₃.r) (f : adjoinTuple K ![Y.u])
    (hf : (f : Ω) = X.C₃.x j) : ‖Y.Q f‖ = ‖X.C₃.x j‖ := by
  let b : centerSubring X.C₃ := ⟨⟨X.C₃.x j, X.C₃.mem_of_mem_centerRing (X.C₃.x_mem j).1⟩, (X.C₃.x_mem j).1⟩
  let b' : centerSubring X.C₄ := ⟨b, X.h₄.le.1.1 b.2⟩
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b b' rfl (X.C₃.isMonomial_monomialCoords j)
  have hu : ‖Y.u‖ = Y.ru := congrArg NNReal.toReal Y.nnnorm_gaussVariable
  have hru : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  have hν : ‖((X.ν₄ : K) : Ω)‖ ≤ Y.ru := by
    have h2 : ‖((X.ν₄ : K) : Ω)‖₊ < Y.ru := lt_of_mul_lt_mul_left (lt_of_le_of_lt X.ν_le.2.2 Y.ru_gt) (by positivity)
    exact_mod_cast h2.le
  have hadm := Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) (fun r hr => X.C₄.valuation_le_one hr) (restrictPoint K.val (centerSubring X.C₄)) (fun _ => rfl)
    (fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)) fun i => by
      have h1 : ‖Y.s' i‖₊ = 1 := by
        have := Y.gauss.1 (Fin.natAdd 1 (Fin.castAdd X.e i)); simpa using this
      have h1' : ‖Y.s' i‖ = 1 := congrArg NNReal.toReal h1
      rw [norm_mul, norm_div, h1', hu, ← mul_div_assoc, mul_one]; exact div_le_one_of_le₀ hν hru.le
  have h2 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy _ hadm).1
  rw [map_one] at h2
  have h3 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt (h2.trans_eq norm_one.symm))
  rw [sub_add_cancel, norm_one, max_eq_right h2.le] at h3
  rw [Y.Q_eq b f hf, hT _ hadm, norm_mul, h3, mul_one]
  simp only [Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl

def ValuePowerIsMonomial {r : ℕ} (x : Fin r → Ω) (z : Ω) : Prop := ∃ n : ℕ, 0 < n ∧ ∃ α : Fin r → ℤ, normValuation Ω z ^ n = normValuation Ω (laurentMonomial x α)

theorem ValuePowerIsMonomial.mul {r : ℕ} {x : Fin r → Ω} (hx : ∀ i, x i ≠ 0) {z z' : Ω} (h : ValuePowerIsMonomial x z) (h' : ValuePowerIsMonomial x z') : ValuePowerIsMonomial x (z * z') := by
  obtain ⟨n, hn, α, e⟩ := h
  obtain ⟨m, hm, β, e'⟩ := h'
  refine ⟨n * m, Nat.mul_pos hn hm, (m : ℤ) • α + (n : ℤ) • β, ?_⟩
  rw [laurentMonomial_add hx, laurentMonomial_zsmul, laurentMonomial_zsmul, map_mul, map_mul, map_zpow₀, map_zpow₀, ← e, ← e', zpow_natCast, zpow_natCast,
    mul_pow, ← pow_mul, ← pow_mul, mul_comm m n]

theorem ValuePowerIsMonomial.zpow {r : ℕ} {x : Fin r → Ω} {z : Ω} (h : ValuePowerIsMonomial x z) (t : ℤ) : ValuePowerIsMonomial x (z ^ t) := by
  obtain ⟨n, hn, α, e⟩ := h
  refine ⟨n, hn, t • α, ?_⟩
  rw [laurentMonomial_zsmul, map_zpow₀, map_zpow₀, ← e, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem ValuePowerIsMonomial.laurentMonomial {r m : ℕ} {x : Fin r → Ω} (hx : ∀ i, x i ≠ 0) {y : Fin m → Ω} (h : ∀ i, ValuePowerIsMonomial x (y i)) (β : Fin m → ℤ) :
    ValuePowerIsMonomial x (Desingularization.LogResolution.LocalMonomialization.laurentMonomial y β) :=
  Finset.prod_induction _ (ValuePowerIsMonomial x) (fun _ _ => ValuePowerIsMonomial.mul hx) ⟨1, one_pos, 0, by simp [Desingularization.LogResolution.LocalMonomialization.laurentMonomial]⟩ fun i _ => (h i).zpow _

theorem ValuePowerIsMonomial.of_normValuation_pow_eq {r : ℕ} {x : Fin r → Ω} {z z' : Ω} {n : ℕ} (hn : 0 < n) (e : normValuation Ω z ^ n = normValuation Ω z') (h : ValuePowerIsMonomial x z') : ValuePowerIsMonomial x z := by
  obtain ⟨m, hm, α, e'⟩ := h
  exact ⟨n * m, Nat.mul_pos hn hm, α, by rw [pow_mul, e, e']⟩

theorem ratRankAdjoinLe : RatRankAdjoinLe (X := X) (Y := Y) := by
  intro Z hZ
  obtain ⟨hB, hc, hΩ, hk, -⟩ := hZ
  have := hΩ; have := hk; have := hc
  obtain ⟨q, _, _, hk'⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hx := Z.R₁.valIndep.1
  have inV : ∀ z ∈ Z.Qb.fieldRange, z ≠ 0 → ValuePowerIsMonomial Z.R₁.x z := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk' Z.R₁
  have hr : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i := fun i =>
    Fin.cases Y.ru_pos (fun j => (Z.r_mem j).1) i
  have hGT := isGaussTuple_of_isGaussTuple_of_pos hr (isGaussTuple_variables Z)
  have hx3 : ∀ j, ValuePowerIsMonomial Z.R₁.x (X.C₃.x j) := fun j => by
    let f : adjoinTuple K ![Y.u] := ⟨X.C₃.x j, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (X.C₃.mem_of_mem_centerRing (X.C₃.x_mem j).1)⟩
    let f' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨X.C₃.x j, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) f.2⟩
    have hn := norm_embedding_eq_norm_thirdChart_coord Y j f rfl
    refine ValuePowerIsMonomial.of_normValuation_pow_eq one_pos (z' := Y.Q f) (by rw [pow_one]; exact NNReal.eq hn.symm)
      (inV _ ⟨f', Z.Qb_Q f f' rfl⟩ fun h => ?_)
    rw [h, norm_zero] at hn; exact X.C₃.valIndep.1 j (norm_eq_zero.1 hn.symm)
  have hv : ∀ i, ValuePowerIsMonomial Z.R₁.x (allGaussVars Z i) := fun i => by
    refine inV _ ?_ (hGT.1 i)
    refine Fin.cases ?_ (fun j => ?_) i
    · have huK : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)
      exact ⟨⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) huK⟩,
        (Z.Qb_Q ⟨Y.u, huK⟩ _ rfl).trans (Y.Q_u _ rfl)⟩
    · exact ⟨⟨Z.b j, (le_sup_right : adjoin k (Set.range Z.b) ≤ _) (subset_adjoin k _ ⟨j, rfl⟩)⟩, Z.Qb_b j _ rfl⟩
  have hS : MonomialValuesSpan (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) Z.R₁.x := fun f hf h0 => by
    obtain ⟨h, hh, hh0, β, e⟩ := exists_valuation_eq_mul_laurentMonomial_of_isGaussTuple hGT (adjoinTuple_variables Z).symm hf h0
    obtain ⟨m, hm, α, hα⟩ := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk' X.C₃ h hh hh0
    exact ValuePowerIsMonomial.of_normValuation_pow_eq one_pos (by rw [pow_one]; exact e) (ValuePowerIsMonomial.mul hx (ValuePowerIsMonomial.of_normValuation_pow_eq hm hα (ValuePowerIsMonomial.laurentMonomial hx hx3 α)) (ValuePowerIsMonomial.laurentMonomial hx hv β))
  exact csSup_le' fun m ⟨y, hy⟩ => le_of_monomialValuesSpan hx hS y hy

theorem pushDown_ratRank_eq : PushedRatRankEq (X := X) (Y := Y) := pushDown_ratRank_eq_of_ratRankAdjoinLe ratRankAdjoinLe

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
