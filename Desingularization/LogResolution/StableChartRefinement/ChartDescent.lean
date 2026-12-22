module

public import Desingularization.LogResolution.StableChartRefinement.ChartDescentOfToricPoints
public import Desingularization.LogResolution.StableChartRefinement.PushDownChart
public import Desingularization.LogResolution.StableChartRefinement.ProductChartExistence
public import Desingularization.LogResolution.StableChartRefinement.ProductChartHenselization
public import Desingularization.LogResolution.StableChartRefinement.DynamicsBallAndTransport
public import Desingularization.LogResolution.HahnFieldEmbeddings.MonomialBasisChange
public import Desingularization.LogResolution.StableChartRefinement.DynamicsBallOfBallPointLevels
public import Desingularization.LogResolution.StableChartRefinement.BallPointLevelsOfSpecialization
public import Desingularization.LogResolution.StableChartRefinement.UnitTimesMonomial
public import Desingularization.LogResolution.StableChartRefinement.SpecializationProperties
public import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
public import Desingularization.LogResolution.StableChartRefinement.StableToricRefinementOfProductChart
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
public import Desingularization.LogResolution.StableChartRefinement.GaussTuplePermutation
public import Desingularization.LogResolution.ValuationCharts.NewtonIteration
public import Desingularization.LogResolution.StableChartRefinement.BallNormsOfTori
public import Desingularization.LogResolution.HahnFieldEmbeddings.SpecializationExistence
public import Desingularization.LogResolution.HahnFieldEmbeddings.GenericSpecializationNorms
public import Desingularization.LogResolution.StableChartRefinement.HenselianFunctionsMapBall
public import Desingularization.LogResolution.StableChartRefinement.HenselianFunctionsIntoSubalgebra
public import Desingularization.LogResolution.HahnFieldEmbeddings.BoundaryParameterPreimages

@[expose] public section

section SpecializationWithCharts

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem specialisationWithChartsExists_of_mapsIntoHenselization (hL : MapsIntoHenselizationOfProductChart (X := X) (Y := Y)) (hK : SpecialisationChartExists (X := X) (Y := Y)) :
    SpecialisationWithChartsExists (X := X) (Y := Y) := by
  intro Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ hA₂ hC₂ C₂' A₂' g1 g2 g3 g4 g5 g6 g7 g8 gH1 gH2
  have hP : IsProductChart Z A₂ C₂' A₂' := ⟨g1, g2, g3, g5, g6, g7, g4⟩
  obtain ⟨c, ϑ, hϑ, C', q0, q1, q2, q3, q4, q5⟩ := hK Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ C₂' A₂' hA₂ hC₂ hP g8 gH1 gH2
  obtain ⟨hA1, hA1c, hA1v⟩ := isAffineModel_adjoinVars hB Z
  exact ⟨ϑ, adjoinVars Z, C', ⟨c, hϑ.1⟩, hϑ.2, hA1, hA1c, hA1v, q0,
    hL Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hϑ, q1, q2, q3, q4, q5⟩

theorem specialisationWithChartsExists_of_henselianFunctionValues (hHenselValues : HenselianFunctionValuesMemHenselization k Ω) (hK : SpecialisationChartExists (X := X) (Y := Y)) : SpecialisationWithChartsExists (X := X) (Y := Y) :=
  specialisationWithChartsExists_of_mapsIntoHenselization (mapsIntoHenselizationOfProductChart_of_henselianFunctionValues hHenselValues) hK

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end SpecializationWithCharts

section SpecializationChartOfDynamicsBall

section MonomialZPow

open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics.Specialization.MonomialPowers
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {L L' : IntermediateField k Ω}
variable {κg : Subfield Ω}

theorem zpow_mem_of_norm_eq_one (S : Subalgebra k Ω) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) {v : Ω} (hv : v ∈ S)
    (h1 : ‖v‖ = 1) (n : ℤ) : v ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem hv m
  · rw [zpow_neg, zpow_natCast]
    refine hinv _ (pow_mem hv m) ?_
    show ‖v ^ m‖₊ = 1
    ext
    simp [h1]

theorem exists_zpow_div_mem_of_isMonomial (C₂' : ValuationChart (normValuation Ω) L) (C' : ValuationChart (normValuation Ω) L') (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (hR : ∀ f ∈ C₂'.R, f ∈ S)
    (q4 : ∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization κg (normValuation Ω) C'.R ∧
      ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1) {ψ : Ω} (hψ : C₂'.IsMonomial ψ) :
    ∃ e : Fin C'.r → ℤ, ψ / ∏ l, C'.x l ^ e l ∈ localHenselization κg (normValuation Ω) C'.R ∧ ‖ψ / ∏ l, C'.x l ^ e l‖ = 1 := by
  classical
  choose E hE hE1 using q4
  obtain ⟨u, hu, hu1, a, rfl⟩ := hψ
  have hm : (∏ l, C'.x l ^ (∑ j, a j • E j) l) = ∏ j, (∏ l, C'.x l ^ E j l) ^ a j := by
    change laurentMonomial C'.x (∑ j, a j • E j) = ∏ j, laurentMonomial C'.x (E j) ^ a j
    rw [Desingularization.LogResolution.AdditiveWords.MonomialChartExtension.laurentMonomial_sum C'.monomialCoords_ne_zero]
    exact Finset.prod_congr rfl fun j _ => laurentMonomial_zsmul _ _
  have hq : u * (∏ j, C₂'.x j ^ a j) / ∏ l, C'.x l ^ (∑ j, a j • E j) l =
      u * ∏ j, (C₂'.x j / ∏ l, C'.x l ^ E j l) ^ a j := by
    rw [hm, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [div_zpow]
  have hvS : ∀ j, C₂'.x j / ∏ l, C'.x l ^ E j l ∈ S := fun j => by
    rw [← SetLike.mem_coe, hS]
    exact hE j
  have hu' : ‖u‖ = 1 := by
    have h : ‖u‖₊ = 1 := hu1
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  refine ⟨∑ j, a j • E j, ?_, ?_⟩
  · rw [hq, ← hS, SetLike.mem_coe]
    exact mul_mem (hR u hu) (prod_mem fun j _ => zpow_mem_of_norm_eq_one S hinv (hvS j) (hE1 j) (a j))
  · rw [hq, norm_mul, norm_prod, hu', one_mul]
    exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hE1 j, one_zpow]

end ChartDynamics.Specialization.MonomialPowers
end Desingularization.LogResolution.PushedBall

end MonomialZPow

section SpecializationChartOfDynamicsBall

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem specialisationChartExists_of_dynamicsBallEqUnitBall (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hT : SpecialisationExists (X := X) (Y := Y)) (hG : GenericSpecialisationPreservesNorms (X := X) (Y := Y))
    (hC : PushDownChartExists (X := X) (Y := Y)) (hB : DynamicsBallEqUnitBall (X := X) (Y := Y)) : SpecialisationChartExists (X := X) (Y := Y) := by
  classical
  intro Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hBig hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ C₂' A₂' hA₂ hC₂ hP hX hH1 hH2
  obtain ⟨H₀, H₁, hR, hEq⟩ := hC Z j hj hBig hc hΩ hk hIF hVF hGK A₂ C₂' A₂' hA₂ hC₂ hP hX hH1 hH2
  obtain ⟨H₂, hball⟩ := hB Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hBig hc hΩ hk hIF hTp hGc1 hGc2 H₀ hR
  obtain ⟨c, hc'⟩ := hG Z j hj hBig hc hΩ hk (H₁ ∪ H₂)
  obtain ⟨ϑ, hϑ⟩ := hT Z j hj hBig hc hΩ hk c
  have hgood := hc' ϑ hϑ
  have g1 : ∀ h ∈ H₁, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hgood h (Finset.mem_union_left _ hh)
  have g2 : ∀ h ∈ H₂, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hgood h (Finset.mem_union_right _ hh)
  obtain ⟨C', hCR, hx, q1, q2, q3, q4⟩ := hEq c ϑ hϑ g1
  obtain ⟨⟨S', hS', -, -, hinv⟩, -⟩ := hLF _ _ C' hCR.2.2.2
  have hA : ∀ f ∈ A₂', f ∈ S' := fun f hf => by rw [← SetLike.mem_coe, hS']; exact q1 f hf
  have hcen : ∀ f ∈ centerLocalization (normValuation Ω) A₂', f ∈ S' := by
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    rw [div_eq_mul_inv]
    exact mul_mem (hA g hg) (hinv h (hA h hh) (by simpa using h1))
  have hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R := fun f hf => by
    rw [← hS']; exact hcen f (by rw [← hP.2.1]; exact hP.2.2.2.2.2.2 hf)
  have hv : ∀ i, allGaussVars Z i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R := fun i => by
    rw [← hS']; exact hcen _ (by rw [← hP.2.1]; exact hP.2.2.1.1 (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨i, rfl⟩)))
  have hR2 : ∀ f ∈ C₂'.R, f ∈ S' := fun f hf => hcen f (by rw [← hP.2.1]; exact hf)
  have hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1 := fun i =>
    MonomialPowers.exists_zpow_div_mem_of_isMonomial C₂' C' S' hS' hinv hR2 q4 (hP.2.2.2.1 i)
  have hxv : ∀ i, ∃ e : Fin C'.r → ℤ, allGaussVars Z i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖allGaussVars Z i / ∏ l, C'.x l ^ e l‖ = 1 := fun i =>
    MonomialPowers.exists_zpow_div_mem_of_isMonomial C₂' C' S' hS' hinv hR2 q4 (hP.2.2.2.2.1 i)
  exact ⟨c, ϑ, hϑ, C', hCR.2, q1, q2, q3, q4, hball c ϑ hϑ g2 C' hCR hx hC2 hv hx2 hxv⟩

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end SpecializationChartOfDynamicsBall

end SpecializationChartOfDynamicsBall

section ThirdChartSpecialization

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def uInField (Z : GaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    ((le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))⟩

theorem uInField_ne_zero (Z : GaussExtension Y) : uInField Z ≠ 0 := fun h => gaussVariable_ne_zero Y (congrArg Subtype.val h)

theorem apply_uInField_of_isSpecializationAt {Z : GaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    (hϑ : IsSpecialisationAt Z j c ϑ) : ϑ (uInField Z) = Y.u := hϑ.2 0 (uInField Z) rfl

def generatorInField (Z : GaussExtension Y) (j : Fin Z.m) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨Z.b j, (le_sup_right : IntermediateField.adjoin k (Set.range Z.b) ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)⟩

noncomputable def generatorDivU (Z : GaussExtension Y) (j : Fin Z.m) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := generatorInField Z j / uInField Z

theorem apply_generatorDivU_of_isSpecializationAt {Z : GaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    (hϑ : IsSpecialisationAt Z j c ϑ) : ϑ (generatorDivU Z j) = Z.b j / Y.u := by
  rw [generatorDivU, map_div₀, apply_uInField_of_isSpecializationAt hϑ, hϑ.2 j.succ (generatorInField Z j) rfl]; rfl

theorem extendedPoint_uInField (Z : GaussExtension Y) : Z.Qb (uInField Z) = Y.u :=
  Z.Qb_Q ⟨Y.u, (le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)⟩ (uInField Z) rfl |>.trans (Y.Q_u _ rfl)

theorem extendedPoint_generatorDivU_mem_centerRing (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) : Z.Qb (generatorDivU Z j) ∈ Z.R₁.R := by
  rw [generatorDivU, map_div₀, extendedPoint_uInField, Z.Qb_b j (generatorInField Z j) rfl]
  exact gaussVars_div_mem_centerRing Z hj Z.R₁ Z.mono.1 (Z.mono.2 j)

theorem thirdScale_ne_zero : ((X.ν₃ : K) : Ω) ≠ 0 := by
  obtain ⟨e, -, he1, α, hα⟩ := (X.h₃ true).mono
  rw [hα]
  refine mul_ne_zero (fun h => ?_) (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (X.C₃.valIndep.1 l))
  rw [h, map_zero] at he1; exact zero_ne_one he1

noncomputable def nuThreeDivU (Z : GaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ofBaseField Z (X.ν₃ : K) / uInField Z
noncomputable def nuTwoDivU (Z : GaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ofBaseField Z (X.ν₂ : K) / uInField Z

theorem mem_centerRing_of_isMultipleOfFullMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {ψ : Ω} (h : C.IsMultipleOfFullMonomial ψ) : ψ ∈ C.R := by
  have hne : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C.valIndep.1 i)
  have e : ψ = (ψ / ∏ i, C.x i) * ∏ i, C.x i := (div_mul_cancel₀ ψ hne).symm
  rw [e]; exact mul_mem h (prod_mem fun i _ => (C.x_mem i).1)

theorem extendedPoint_nuThreeDivU_mem_centerRing (Z : GaussExtension Y) : Z.Qb (nuThreeDivU Z) ∈ Z.R₁.R := mem_centerRing_of_isMultipleOfFullMonomial _ (Z.nu (nuThreeDivU Z) rfl)

theorem extendedPoint_nuTwoDivU_mem_centerRing (Z : GaussExtension Y) : Z.Qb (nuTwoDivU Z) ∈ Z.R₁.R := by
  have h3 : ofBaseField Z (X.ν₃ : K) ≠ 0 := fun h => thirdScale_ne_zero (X := X) (congrArg Subtype.val h)
  have e : nuTwoDivU Z = ofBaseField Z (X.ν₂ : K) / ofBaseField Z (X.ν₃ : K) * nuThreeDivU Z := by
    simp only [nuTwoDivU, nuThreeDivU]; field_simp
  rw [e, map_mul]
  refine mul_mem ?_ (extendedPoint_nuThreeDivU_mem_centerRing Z)
  exact (Z.above _ X.ratio.1).1

noncomputable def chartCoordInField (Z : GaussExtension Y) (i : Fin X.C₂.r) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ofBaseField Z ⟨X.C₂.x i, secondChart_monomialCoords_mem i⟩

theorem secondChart_monomialCoords_mem_thirdChart (i : Fin X.C₂.r) : X.C₂.x i ∈ X.C₃.R := (X.h₃ true).le.1.1 (X.C₂.x_mem i).1

theorem isMonomial_extendedPoint_chartCoordInField (Z : GaussExtension Y) (i : Fin X.C₂.r) : Z.R₁.IsMonomial (Z.Qb (chartCoordInField Z i)) :=
  (Z.above (chartCoordInField Z i) (secondChart_monomialCoords_mem_thirdChart i)).2.2 ((X.h₃ true).le.2 i)

theorem norm_specialization_secondChart_monomialCoords (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k)
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ) (i : Fin X.C₂.r) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = X.C₂.x i) : ‖ϑ f‖ = ‖X.C₂.x i‖ := by
  haveI := hc; haveI := hΩ
  let b3 : centerSubring X.C₃ := ⟨⟨X.C₂.x i, secondChart_monomialCoords_mem i⟩, secondChart_monomialCoords_mem_thirdChart i⟩
  let b' : centerSubring X.C₄ := ⟨b3, X.h₄.le.1.1 b3.2⟩
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b3 b' rfl ((X.h₃ true).le.2 i)
  have eth := apply_eq_fourthPointMap_of_isSpecialisationAt hB hc hΩ hk hj hϑ b3 f hf
  have h2 := IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy (pointAtParameter Y (constantsAtRatio Z j c)) (isAdmissible_pointAtParameter (norm_constantsAtRatio_le_one hB Z hj c))
  rw [map_one] at h2
  have hy1 : ‖y (pointAtParameter Y (constantsAtRatio Z j c))‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one h2.1
  have e : pointAtParameter Y (constantsAtRatio Z j c) (MvPolynomial.C b') = X.C₂.x i := by
    simp only [pointAtParameter, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [eth, hT _ (isAdmissible_pointAtParameter (norm_constantsAtRatio_le_one hB Z hj c)), e, norm_mul, hy1, mul_one]

theorem eventuallySpecializationProperties (hTowerExtensionInverse : ThetaInverseExtensionComp (X := X)) (hV : IsValuedFunctionFieldOverGround κg K) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) :
    BallPoints.SecondChartExtension.EventuallySpecializationProperties (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hB, hc, hΩ, hk, -, -, -, -, hG0⟩ := hC
  have hG : IsChartRingGenerator Z H₀ := hG0
  obtain ⟨H1, hH1⟩ := exists_preservesNormsOn_thirdChart_mem_centerRing hB hc hΩ hk hj hG
  obtain ⟨H2, hH2⟩ := exists_preservesNormsOn_isMonomial hG (chartCoordInField Z) (isMonomial_extendedPoint_chartCoordInField Z)
  obtain ⟨H3, hH3⟩ := exists_preservesNormsOn_family_mem_centerRing hG ![nuThreeDivU Z, nuTwoDivU Z, generatorDivU Z j] (fun l => by
    fin_cases l
    · exact extendedPoint_nuThreeDivU_mem_centerRing Z
    · exact extendedPoint_nuTwoDivU_mem_centerRing Z
    · exact extendedPoint_generatorDivU_mem_centerRing Z hj)
  refine ⟨H1 ∪ H2 ∪ H3, fun c ϑ C' S hGd hK => ?_⟩
  obtain ⟨hϑ, hR, hX, -, -, -, -, -⟩ := hGd
  have hK1 : PreservesNormsOn Z H1 ϑ := fun h hh => hK h (by simp [hh])
  have hK2 : PreservesNormsOn Z H2 ϑ := fun h hh => hK h (by simp [hh])
  have hPreservesNormsH3 : PreservesNormsOn Z H3 ϑ := fun h hh => hK h (by simp [hh])
  have hChartImageMem := hH1 c ϑ hϑ hK1 C' hR
  have h3u : ϑ (nuThreeDivU Z) ∈ C'.R := (hH3 ϑ hPreservesNormsH3 C' hR 0).1
  have h2u : ϑ (nuTwoDivU Z) ∈ C'.R := (hH3 ϑ hPreservesNormsH3 C' hR 1).1
  have hom : Z.b j / Y.u ∈ C'.R := by rw [← apply_generatorDivU_of_isSpecializationAt hϑ]; exact (hH3 ϑ hPreservesNormsH3 C' hR 2).1
  have hcA : ∀ i, constantsAtRatio Z j c i ∈ C'.R := fun i => Desingularization.LogResolution.AdditiveActions.GaussTupleNorms.aeval_mem C'.R hom (c i)
  obtain ⟨Sh, hSh, hRS, -, -⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C' hR.2.2.2
  have hSl : ∀ x, x ∈ Sh → x ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R := fun x hx => by rw [← hSh]; exact hx
  have hu : ϑ (uInField Z) = Y.u := apply_uInField_of_isSpecializationAt hϑ
  have e3 : ϑ (ofBaseField Z (X.ν₃ : K)) = ϑ (nuThreeDivU Z) * Y.u := by
    have hm : ofBaseField Z (X.ν₃ : K) = nuThreeDivU Z * uInField Z := by simp only [nuThreeDivU]; rw [div_mul_cancel₀ _ (uInField_ne_zero Z)]
    rw [hm, map_mul, hu]
  have e2 : ϑ (ofBaseField Z (X.ν₂ : K)) = ϑ (nuTwoDivU Z) * Y.u := by
    have hm : ofBaseField Z (X.ν₂ : K) = nuTwoDivU Z * uInField Z := by simp only [nuTwoDivU]; rw [div_mul_cancel₀ _ (uInField_ne_zero Z)]
    rw [hm, map_mul, hu]
  have hNu : ∀ i, ϑ (ofBaseField Z (X.ν₃ : K)) * parameterDivUnit Y (constantsAtRatio Z j c) i ∈ C'.R := fun i => by
    have e : ϑ (ofBaseField Z (X.ν₃ : K)) * parameterDivUnit Y (constantsAtRatio Z j c) i = ϑ (nuThreeDivU Z) * constantsAtRatio Z j c i := by
      rw [e3, parameterDivUnit]; field_simp [gaussVariable_ne_zero Y]
    rw [e]; exact mul_mem h3u (hcA i)
  have hT3 := secondChart_mem_localHenselization_of_isSpecializationAt hB hc hΩ hk hTowerExtensionInverse hV hGa hj hϑ hR.2.2.2 hChartImageMem hNu
  refine ⟨?_, fun f hf => ?_, fun i f hf => ?_⟩
  · obtain ⟨y, hy, -, hyv⟩ := hT3.2.1 X.ν₂ (X.h₂ true).mono
    have e : ((X.ν₂ : K) : Ω) / Y.u = ϑ (nuTwoDivU Z) * y := by
      rw [hyv, e2]; field_simp [gaussVariable_ne_zero Y]
    rw [e]
    have hy' : y ∈ Sh := by rw [← SetLike.mem_coe, hSh]; exact hy
    exact hSl _ (mul_mem (hRS h2u) hy')
  · let b3 : centerSubring X.C₃ := ⟨⟨f, mem_of_mem_centerRing X.C₂ hf⟩, (X.h₃ true).le.1.1 hf⟩
    refine ⟨hSl _ (hRS (hChartImageMem b3 f rfl)), ?_⟩
    rw [apply_eq_fourthPointMap_of_isSpecialisationAt hB hc hΩ hk hj hϑ b3 f rfl]
    exact (norm_fourthPointMap_constantsAtRatio_sub_lt_one (Y := Y) hB hc hΩ hj c b3).1
  · refine ⟨norm_specialization_secondChart_monomialCoords hB hc hΩ hk hj hϑ i f hf, ?_⟩
    obtain ⟨ε, e, hε, hε1, hεe⟩ := hH2 ϑ hK2 C' hR hX i
    have hf' : f = chartCoordInField Z i := Subtype.ext hf
    have hne : ∏ l, C'.x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (C'.valIndep.1 l))
    refine ⟨e, ?_, ?_⟩
    · rw [hf', hεe, mul_div_cancel_right₀ _ hne]; exact hSl _ (hRS hε)
    · rw [hf', hεe, mul_div_cancel_right₀ _ hne]; exact hε1

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end ThirdChartSpecialization

section StableToricRefinementOfBallNorms

open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace StableToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem stableToricRefinementExists_of_preservesBallNorms (hStableToricRefinementOfBallBound : ExistsStableRefinementOfFull k Ω (normValuation Ω)) (hBallNormTransferFamilies : PreservesBallNormsFamilies (X := X) (Y := Y)) (hBT : PreservesBallNormsTori (X := X) (Y := Y)) :
    ChartDynamics.StableToricRefinementExists (X := X) (Y := Y) := by
  intro Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := by
    intro c hc
    change ‖algebraMap k Ω c‖₊ = 1
    exact NNReal.eq (by simpa using hB.triv c hc)
  exact stableToricRefinementExists_of_existsProductChart hStableToricRefinementOfBallBound (stabilityProperties hw) (existsProductChart hw)
    (chartHenselizationClosed_of_chartIsIntegrallyClosed hw (LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw))
    hBallNormTransferFamilies hBT Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk

end StableToricRefinement

end Desingularization.LogResolution.PushedBall

end StableToricRefinementOfBallNorms

section MapsBallOfHenselianCommutation

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mapsBallInto_of_henselianCommutesWithPoint (hQ : SecondChartExtension.BallPointsExtend (X := X) (Y := Y)) (hT : SecondChartExtension.ThetaBallPointsExtend (X := X) (Y := Y))
    (hA : HenselianCommutesWithPoint (X := X) (Y := Y)) (hB : ShiftedDynamicsMapsInto (X := X) (Y := Y)) : MapsBallInto (X := X) (Y := Y) :=
  mapsBallInto_of_henselianFunctionsMapIntoSubalgebra hQ hT henselianFunctionsMapIntoSubalgebra hA hB

theorem mapsBallOnto_of_henselianCommutesWithPoint (hQ : SecondChartExtension.BallPointsExtend (X := X) (Y := Y)) (hT : SecondChartExtension.ThetaBallPointsExtend (X := X) (Y := Y))
    (hA : HenselianCommutesWithPoint (X := X) (Y := Y)) (hAi : InverseDynamicsMapsIntoBall (X := X) (Y := Y)) (hB : ShiftedDynamicsSurjects (X := X) (Y := Y)) :
    MapsBallOnto (X := X) (Y := Y) :=
  mapsBallOnto_of_henselianFunctionsMapIntoSubalgebra hQ hT henselianFunctionsMapIntoSubalgebra hA hAi hB

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end MapsBallOfHenselianCommutation

universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace ChartDescentCriteria

theorem hasChartDescent_of_mapsBall_of_existsRefinedSecondChart
    (hMapsBallInto : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.MapsBallInto (X := X) (Y := Y))
    (hUnderStanding : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.MapsBallOnto (X := X) (Y := Y))
    (hBform : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinement.PreservesBallNormsFamilies (X := X) (Y := Y))
    (hC2 : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ExistsRefinedSecondChart (X := X) (Y := Y)) : HasChartDescent.{u} := by
  refine UnitBallMoves.hasChartDescent_of_henselianAndToricPoints ?_ ?_ ?_ hC2 ?_ ?_ ?_ ?_ ?_
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ _
    exact GenericDynamics.dynamicsExists
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    have hw := ChartCompatibility.normValuation_algebraMap_eq_one hB
    exact Specialization.specialisationWithChartsExists_of_henselianFunctionValues (henselianFunctionValuesMemHenselization hw)
      (Specialization.specialisationChartExists_of_dynamicsBallEqUnitBall ha (HahnFieldRefinements.chartHenselizationClosed hw) specialisationExists genericSpecialisationPreservesNorms GenericDynamics.pushDownChartExists
        (Specialization.BallPoints.dynamicsBallEqUnitBall_of_ballPointsInLevel (Specialization.BallPoints.ballPointsInLevel_of_eventuallySpecializationProperties (Specialization.PushedChart.PushedChartHenselizationContains.eventuallySpecializationProperties thetaInverseExtensionComp hv ha))
          (hMapsBallInto k κ p hinf κg K N a n FF nA ℓA X Y hv ha) (hUnderStanding k κ p hinf κg K N a n FF nA ℓA X Y hv ha)))
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact StableToricRefinement.stableToricRefinementExists_of_preservesBallNorms (HahnFieldRefinements.existsStableRefinementOfFull_of_isLargeHahnField hB) (hBform k κ p hinf κg K N a n FF nA ℓA X Y hv ha)
      (StableToricRefinement.preservesBallNormsTori_of_isGenericAtIdentity StableToricRefinement.isGenericAtIdentity)
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ _ Z
    exact StableToricRefinement.isGenericAtIdentity Z
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact pointsExtendToHenselization (ChartCompatibility.normValuation_algebraMap_eq_one hB)
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact pointsExtendToToricRefinement (ChartCompatibility.normValuation_algebraMap_eq_one hB)
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact stabilityProperties (ChartCompatibility.normValuation_algebraMap_eq_one hB)
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact existsProductChart (ChartCompatibility.normValuation_algebraMap_eq_one hB)

theorem hasChartDescent_of_henselianCommutesWithPoint
    (hA : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.HenselianCommutesWithPoint (X := X) (Y := Y))
    (hAi : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.InverseDynamicsMapsIntoBall (X := X) (Y := Y))
    (hB : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.ShiftedDynamicsMapsInto (X := X) (Y := Y))
    (hB' : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.ShiftedDynamicsSurjects (X := X) (Y := Y))
    (hBform : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinement.PreservesBallNormsFamilies (X := X) (Y := Y))
    (hC2 : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ExistsRefinedSecondChart (X := X) (Y := Y)) : HasChartDescent.{u} := by
  refine hasChartDescent_of_mapsBall_of_existsRefinedSecondChart ?_ ?_ hBform hC2
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    exact Specialization.BallPoints.mapsBallInto_of_henselianCommutesWithPoint Specialization.BallPoints.SecondChartExtension.ballPointsExtend
      (Specialization.BallPoints.SecondChartExtension.thetaBallPointsExtend_of_eventuallySpecializationProperties (Specialization.PushedChart.PushedChartHenselizationContains.eventuallySpecializationProperties thetaInverseExtensionComp hv ha))
      (hA k κ p hinf κg K N a n FF nA ℓA X Y hv ha) (hB k κ p hinf κg K N a n FF nA ℓA X Y hv ha)
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    exact Specialization.BallPoints.mapsBallOnto_of_henselianCommutesWithPoint Specialization.BallPoints.SecondChartExtension.ballPointsExtend
      (Specialization.BallPoints.SecondChartExtension.thetaBallPointsExtend_of_eventuallySpecializationProperties (Specialization.PushedChart.PushedChartHenselizationContains.eventuallySpecializationProperties thetaInverseExtensionComp hv ha))
      (hA k κ p hinf κg K N a n FF nA ℓA X Y hv ha) (hAi k κ p hinf κg K N a n FF nA ℓA X Y hv ha)
      (hB' k κ p hinf κg K N a n FF nA ℓA X Y hv ha)

theorem hasChartDescent_of_inverseDynamics_of_shiftedDynamics
    (hAi : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.InverseDynamicsMapsIntoBall (X := X) (Y := Y))
    (hB : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.ShiftedDynamicsMapsInto (X := X) (Y := Y))
    (hB' : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.ShiftedDynamicsSurjects (X := X) (Y := Y))
    (hBform : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinement.PreservesBallNormsFamilies (X := X) (Y := Y)) : HasChartDescent.{u} := by
  refine hasChartDescent_of_henselianCommutesWithPoint ?_ hAi hB hB' hBform ?_
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    obtain ⟨hBg, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact AdditiveWords.henselianCommutesWithPoint_of_henselianFunctionValues (henselianFunctionValuesMemHenselization (ChartCompatibility.normValuation_algebraMap_eq_one hBg))
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ _
    exact AdditiveWords.existsRefinedSecondChart

end ChartDescentCriteria
end ChartDynamics
end Desingularization.LogResolution.PushedBall
