module

public import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
public import Desingularization.LogResolution.StableChartRefinement.UniformNormBound
public import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinNorms
public import Desingularization.LogResolution.StableChartRefinement.BallPoints
public import Desingularization.LogResolution.StableChartRefinement.ProductChartExistence
public import Desingularization.LogResolution.StableChartRefinement.LogNormalizer

@[expose] public section

section AlgHomNormBounds

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem norm_algHom_le_max {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) (f : S) :
    ‖π f‖ ≤ max ‖π f - f‖ ‖(f : Ω)‖ := by
  have h : π f = (π f - (f : Ω)) + (f : Ω) := by rw [sub_add_cancel]
  rw [h]
  exact IsUltrametricDist.norm_add_le_max _ _ |>.trans_eq (by rw [← h])

theorem norm_algHom_le_one {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) (f : S)
    (hf : ‖(f : Ω)‖ ≤ 1) : ‖π f‖ ≤ 1 :=
  le_trans (norm_algHom_le_max π hπ f) (max_le (le_of_lt (hπ f)) hf)

theorem norm_algHom_lt_one {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) (f : S)
    (hf : ‖(f : Ω)‖ < 1) : ‖π f‖ < 1 :=
  lt_of_le_of_lt (norm_algHom_le_max π hπ f) (max_lt (hπ f) hf)

theorem isPresentedFunctionWithResidue_comm_algHom [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] {L : IntermediateField k Ω}
    (C : ValuationChart (normValuation Ω) L) (hG : C.IsCenterOfFiniteType κg) (hT : IsFull (normValuation Ω) L) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R)
    {A : Type u} [CommRing A] {gA : Subring A} (I : Ideal A) (F : (A →+* Ω) → Ω) (a₀ : A) (hF : IsPresentedFunctionWithResidue gA I F a₀)
    (σ : A →+* S) (hσ : Desingularization.HenselianFunctions.IsAdmissible I ((S.val : S →+* Ω).comp σ))
    (hl : IsGround gA → ∃ ι : gA →+* κg, Function.Surjective ι ∧ ∀ c : gA, ‖(σ c : Ω) - ι c‖ < 1)
    (π : S →ₐ[k] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) :
    ∃ z : S, (z : Ω) = F ((S.val : S →+* Ω).comp σ) ∧ F ((π : S →+* Ω).comp σ) = π z := by
  obtain ⟨z, h1, h2⟩ := LocalHenselizationNorms.exists_presentedFunction_comp_eq_apply C hG hT S hS hF σ hσ.2 hl
  obtain ⟨⟨S', hS', -, hle, -⟩, -⟩ := HahnFieldRefinements.chartHenselizationClosed (fun c hc => NNReal.eq (norm_algebraMap_eq_one_of_ne_zero c hc)) κg L C hG
  have hb : ∀ f : S, ‖(f : Ω)‖ ≤ 1 := fun f =>
    NNReal.coe_le_one.2 (hle f (by rw [← SetLike.mem_coe, hS', ← hS]; exact f.2))
  exact ⟨z, h1, h2 _ fun f => ⟨norm_algHom_le_one π hπ f (hb f), norm_algHom_lt_one π hπ f⟩⟩

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords

end AlgHomNormBounds

section UnitMulLaurentMonomial

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem inv_mem_localHenselization_of_norm_eq_one [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω}
    (hf : f ∈ localHenselization κg (normValuation Ω) C.R) (h1 : ‖f‖ = 1) : f⁻¹ ∈ localHenselization κg (normValuation Ω) C.R := by
  have e : localHenselization κg (normValuation Ω) C.R = Desingularization.LogResolution.ThickLocalUniformization.henselValues κg C.R.toSubring := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization_centerRing_eq_henselValues κg C
  rw [e] at hf ⊢
  exact (Desingularization.LogResolution.ThickLocalUniformization.henselValues.isValuationLocal_subring (Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isValuationLocal_centerRing C) hf.1).inv f hf h1

def IsUnitMulLaurentMonomial (S : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (z : Ω) : Prop :=
  ∃ E ∈ S, ‖E‖ = 1 ∧ ∃ γ : Fin r → ℤ, z = E * ∏ i, x i ^ γ i

section
variable {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω}

theorem isUnitMulLaurentMonomial_of_norm_eq_one {E : Ω} (hE : E ∈ S) (h1 : ‖E‖ = 1) : IsUnitMulLaurentMonomial S x E := ⟨E, hE, h1, 0, by simp⟩

theorem isUnitMulLaurentMonomial_mul (hx : ∀ i, x i ≠ 0) {f g : Ω} (hf : IsUnitMulLaurentMonomial S x f) (hg : IsUnitMulLaurentMonomial S x g) : IsUnitMulLaurentMonomial S x (f * g) := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  obtain ⟨e', he', he1', b, rfl⟩ := hg
  refine ⟨e * e', mul_mem he he', by rw [norm_mul, he1, he1', one_mul], a + b, ?_⟩
  have h : ∀ i, x i ^ (a + b) i = x i ^ a i * x i ^ b i := fun i => zpow_add₀ (hx i) _ _
  simp only [h, Finset.prod_mul_distrib]
  ring

theorem isUnitMulLaurentMonomial_inv (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : Ω} (hf : IsUnitMulLaurentMonomial S x f) : IsUnitMulLaurentMonomial S x f⁻¹ := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  refine ⟨e⁻¹, hinv e he he1, by rw [norm_inv, he1, inv_one], -a, ?_⟩
  simp only [mul_inv, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem isUnitMulLaurentMonomial_zpow (hx : ∀ i, x i ≠ 0) (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : Ω} (hf : IsUnitMulLaurentMonomial S x f) (n : ℤ) :
    IsUnitMulLaurentMonomial S x (f ^ n) := by
  have hn : ∀ m : ℕ, IsUnitMulLaurentMonomial S x (f ^ m) := by
    intro m
    induction m with
    | zero => simpa using isUnitMulLaurentMonomial_of_norm_eq_one (x := x) (one_mem S) norm_one
    | succ m ih =>
      rw [pow_succ]
      exact isUnitMulLaurentMonomial_mul hx ih hf
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hn m
  · rw [zpow_neg, zpow_natCast]
    exact isUnitMulLaurentMonomial_inv hinv (hn m)

theorem isUnitMulLaurentMonomial_prod (hx : ∀ i, x i ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, IsUnitMulLaurentMonomial S x (f i)) :
    IsUnitMulLaurentMonomial S x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitMulLaurentMonomial_of_norm_eq_one (x := x) (one_mem S) norm_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitMulLaurentMonomial_mul hx (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isUnitMulLaurentMonomial_of_div_monomial_mem (hx : ∀ i, x i ≠ 0) {z : Ω} (e : Fin r → ℤ) (hz : z / ∏ l, x l ^ e l ∈ S)
    (h1 : ‖z / ∏ l, x l ^ e l‖ = 1) : IsUnitMulLaurentMonomial S x z := by
  refine ⟨_, hz, h1, e, ?_⟩
  have hM : ∏ l, x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hx l)
  rw [div_mul_cancel₀ _ hM]
end

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords

end UnitMulLaurentMonomial

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨e, -, he1, a, rfl⟩ := hf
  have he0 : e ≠ 0 := by rintro rfl; simp at he1
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (MonomialElements.monomialCoords_ne_zero C l))

theorem le_adjoinTuple_gaussVars (Z : GaussExtension Y) : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left

theorem gaussVariable_mem_adjoinTuple : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

theorem gaussVariable_mem_adjoinTuple_gaussVars (Z : GaussExtension Y) : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple _ Z.b) gaussVariable_mem_adjoinTuple

theorem extendedPoint_gaussVariable (Z : GaussExtension Y) : Z.Qb ⟨Y.u, gaussVariable_mem_adjoinTuple_gaussVars Z⟩ = Y.u :=
  (Z.Qb_Q ⟨Y.u, gaussVariable_mem_adjoinTuple⟩ _ rfl).trans (Y.Q_u _ rfl)

theorem extendedPoint_coe_eq_embedding (Z : GaussExtension Y) (f : K) : Z.Qb ⟨(f : Ω), le_adjoinTuple_gaussVars Z f.2⟩ =
    Y.Q ⟨(f : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) f.2⟩ := Z.Qb_Q _ _ rfl

theorem norm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖ = Y.ru := by rw [← coe_nnnorm, (MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1]

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := by
  intro h
  have := Y.ru_pos
  have e := norm_gaussVariable Y
  rw [h, norm_zero] at e
  exact absurd e (by exact_mod_cast this.ne)

theorem exists_norm_secondScale_div_eq_norm_monomial [CompleteSpace Ω] (hM : Desingularization.LogResolution.LocalUniformizationCharts.ChartMonomialProperties k Ω (normValuation Ω)) (Z : GaussExtension Y) :
    ∃ γ' : Fin Z.R₁.r → ℤ, (∀ i, 0 ≤ γ' i) ∧ ‖((X.ν₂ : K) : Ω) / Y.u‖ = ‖∏ i, Z.R₁.x i ^ γ' i‖ := by
  set ν2 : Ω := ((X.ν₂ : K) : Ω) with hν2
  set ν3 : Ω := ((X.ν₃ : K) : Ω) with hν3
  have h23 : ν2 ∈ X.C₃.R := (X.h₃ true).le.1.1 X.ν₂.2
  have hm3 : X.C₃.IsMonomial ν3 := (X.h₃ true).mono
  have hm2 : X.C₃.IsMonomial ν2 := MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (X.h₂ true).mono
  have h30 : ν3 ≠ 0 := ne_zero_of_isMonomial X.C₃ hm3
  set n2 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨ν2, le_adjoinTuple_gaussVars Z (X.ν₂ : K).2⟩ with hn2
  set n3 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨ν3, le_adjoinTuple_gaussVars Z (X.ν₃ : K).2⟩ with hn3
  set uu : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨Y.u, gaussVariable_mem_adjoinTuple_gaussVars Z⟩ with huu
  have hn30 : n3 ≠ 0 := fun h => h30 (congrArg Subtype.val h)
  have huu0 : uu ≠ 0 := fun h => gaussVariable_ne_zero Y (congrArg Subtype.val h)
  have hf1c : ((n2 / n3 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = ν2 / ν3 := by simp [hn2, hn3]
  have hA1 := Z.above (n2 / n3) (by rw [hf1c]; exact X.ratio.1)
  have hm1 : X.C₃.IsMonomial (((n2 / n3 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω)) := by
    rw [hf1c, div_eq_mul_inv]; exact MonomialElements.isMonomial_mul _ hm2 (MonomialElements.isMonomial_inv _ hm3)
  have hf2c : ((n3 / uu : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = ν3 / Y.u := by simp [hn3, huu]
  have hA2 := Z.nu (n3 / uu) hf2c
  have hR2 : Z.Qb (n3 / uu) ∈ Z.R₁.R := by
    have hP : ∏ i, Z.R₁.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => MonomialElements.monomialCoords_ne_zero Z.R₁ i
    have e : Z.Qb (n3 / uu) = Z.Qb (n3 / uu) / (∏ i, Z.R₁.x i) * ∏ i, Z.R₁.x i := by
      rw [div_mul_cancel₀ _ hP]
    rw [e]; exact mul_mem hA2 (prod_mem fun i _ => (Z.R₁.x_mem i).1)
  have hA3 := Z.above n3 X.ν₃.2
  have hM2 : Z.R₁.IsMonomial (Z.Qb (n3 / uu)) := by
    rw [map_div₀, huu, extendedPoint_gaussVariable, div_eq_mul_inv]
    exact MonomialElements.isMonomial_mul _ (hA3.2.2 hm3) (MonomialElements.isMonomial_inv _ Z.mono.1)
  have hsplit : n2 / uu = (n2 / n3) * (n3 / uu) := by field_simp
  have hR : Z.Qb (n2 / uu) ∈ Z.R₁.R := by rw [hsplit, map_mul]; exact mul_mem hA1.1 hR2
  have hMo : Z.R₁.IsMonomial (Z.Qb (n2 / uu)) := by
    rw [hsplit, map_mul]; exact MonomialElements.isMonomial_mul _ (hA1.2.2 hm1) hM2
  obtain ⟨ε, hε, hε1, γ', hγ'⟩ := hMo
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε1
  have hpos : ∀ i, 0 ≤ γ' i := by
    refine (hM _ Z.R₁).1 γ' ?_
    have e : ∏ i, Z.R₁.x i ^ γ' i = Z.Qb (n2 / uu) * ε⁻¹ := by rw [hγ']; field_simp
    rw [e]; exact mul_mem hR (MonomialElements.inv_mem_centerRing_of_nnnorm_eq_one _ hε hε1)
  refine ⟨γ', hpos, ?_⟩
  have hq2 : ‖Z.Qb n2‖ = ‖ν2‖ := by
    rw [hn2, extendedPoint_coe_eq_embedding Z (X.ν₂ : K)]
    exact MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨(X.ν₂ : K), h23⟩ hm2 _ rfl
  have hε1' : ‖ε‖ = 1 := by have h : ‖ε‖₊ = 1 := hε1; rw [← coe_nnnorm, h]; rfl
  have e1 : ‖Z.Qb (n2 / uu)‖ = ‖ν2 / Y.u‖ := by
    rw [map_div₀, norm_div, norm_div, hq2, huu, extendedPoint_gaussVariable]
  rw [← e1, hγ', norm_mul, hε1', one_mul]

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords
