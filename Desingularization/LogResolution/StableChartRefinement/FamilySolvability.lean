module

public import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemInverseSolutions
public import Desingularization.LogResolution.StableChartRefinement.ExtensionOverSubalgebraAdjoin
public import Desingularization.LogResolution.StableChartRefinement.GenericSolutionHypotheses
public import Desingularization.HenselianFunctions.PowerShiftEvaluation
public import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemNormBounds

@[expose] public section

section NearAlgHomExtension

section EvalAlongAlgHomNorms

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace AdditiveSystems
open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra k Ω}

theorem norm_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) (x y : ι → Ω) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hxy : ∀ i, ‖x i - y i‖ < 1) : ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j * ∏ i ∈ s, x i - y j * ∏ i ∈ s, y i =
        x j * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x j - y j) * ∏ i ∈ s, y i := by ring
    rw [e]
    have hpy : ‖∏ i ∈ s, y i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hy i
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖x j‖ * ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ 1 * ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ :=
            mul_le_mul_of_nonneg_right (hx j) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact ih
    · rw [norm_mul]
      calc ‖x j - y j‖ * ‖∏ i ∈ s, y i‖ ≤ ‖x j - y j‖ * 1 := mul_le_mul_of_nonneg_left hpy (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hxy j

theorem norm_pow_sub_pow_lt_one (x y : Ω) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 := by
  have := norm_prod_sub_prod_lt_one (Finset.range n) (fun _ => x) (fun _ => y) (fun _ => hx) (fun _ => hy) (fun _ => hxy)
  simpa using this

theorem norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one (ha1 : ∀ i, ‖a i‖ = 1) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (φ : B →ₐ[k] Ω)
    (hφ : ∀ f : B, ‖φ f - f‖ < 1) (α : Fin N → Ω) (hα : ∀ i, ‖α i - a i‖ < 1)
    (p : MvPolynomial (Fin N) B) : ‖evalAlongAlgHom φ α p - aevalOverSubalgebra B a p‖ < 1 := by
  have hα1 : ∀ i, ‖α i‖ = 1 := fun i => by rw [← ha1 i]; exact norm_eq_of_norm_sub_lt (by rw [ha1]; exact hα i)
  rw [evalAlongAlgHom_eq_sum, aevalOverSubalgebra_eq_sum, ← Finset.sum_sub_distrib]
  refine ChartDynamics.UnitBallMoves.norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  have e : φ (p.coeff d) * ∏ i ∈ d.support, α i ^ d i - ((p.coeff d : B) : Ω) * ∏ i ∈ d.support, a i ^ d i =
      (φ (p.coeff d) - ((p.coeff d : B) : Ω)) * ∏ i ∈ d.support, α i ^ d i +
        ((p.coeff d : B) : Ω) * (∏ i ∈ d.support, α i ^ d i - ∏ i ∈ d.support, a i ^ d i) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul, norm_prod_pow_eq_one hα1, mul_one]; exact hφ _
  · rw [norm_mul]
    have hc := hB1 _ (p.coeff d).2
    have hd : ‖∏ i ∈ d.support, α i ^ d i - ∏ i ∈ d.support, a i ^ d i‖ < 1 :=
      norm_prod_sub_prod_lt_one _ (fun i => α i ^ d i) (fun i => a i ^ d i)
        (fun i => by rw [norm_pow, hα1, one_pow]) (fun i => by rw [norm_pow, ha1, one_pow])
        (fun i => norm_pow_sub_pow_lt_one _ _ (hα1 i).le (ha1 i).le (hα i) _)
    calc ‖((p.coeff d : B) : Ω)‖ * ‖∏ i ∈ d.support, α i ^ d i - ∏ i ∈ d.support, a i ^ d i‖ ≤
          1 * ‖∏ i ∈ d.support, α i ^ d i - ∏ i ∈ d.support, a i ^ d i‖ :=
          mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hd

theorem norm_evalAlongAlgHom_eq_one (ha1 : ∀ i, ‖a i‖ = 1) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (φ : B →ₐ[k] Ω)
    (hφ : ∀ f : B, ‖φ f - f‖ < 1) (α : Fin N → Ω) (hα : ∀ i, ‖α i - a i‖ < 1)
    {p : MvPolynomial (Fin N) B} (h : ‖aevalOverSubalgebra B a p‖ = 1) : ‖evalAlongAlgHom φ α p‖ = 1 := by
  rw [← h]; exact norm_eq_of_norm_sub_lt (by rw [h]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 hB1 φ hφ α hα p)

theorem evalAlongAlgHom_div_eq_of_div_eq {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1)
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) (α : Fin N → Ω)
    (hα : ∀ i, ‖α i - a i‖ < 1) {pg ph pg' ph' : MvPolynomial (Fin N) B}
    (hh : ‖aevalOverSubalgebra B a ph‖ = 1) (hh' : ‖aevalOverSubalgebra B a ph'‖ = 1)
    (he : aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph = aevalOverSubalgebra B a pg' / aevalOverSubalgebra B a ph') :
    evalAlongAlgHom φ α pg / evalAlongAlgHom φ α ph = evalAlongAlgHom φ α pg' / evalAlongAlgHom φ α ph' := by
  have ha1 := norm_eq_one_of_isGaussTuple hG
  have h0 : aevalOverSubalgebra B a ph ≠ 0 := fun h => by rw [h, norm_zero] at hh; exact zero_ne_one hh
  have h0' : aevalOverSubalgebra B a ph' ≠ 0 := fun h => by rw [h, norm_zero] at hh'; exact zero_ne_one hh'
  have q0 : evalAlongAlgHom φ α ph ≠ 0 := fun h => by
    have := norm_evalAlongAlgHom_eq_one ha1 hB1 φ hφ α hα hh; rw [h, norm_zero] at this; exact zero_ne_one this
  have q0' : evalAlongAlgHom φ α ph' ≠ 0 := fun h => by
    have := norm_evalAlongAlgHom_eq_one ha1 hB1 φ hφ α hα hh'; rw [h, norm_zero] at this; exact zero_ne_one this
  rw [div_eq_div_iff h0 h0'] at he
  rw [div_eq_div_iff q0 q0']
  have : pg * ph' = pg' * ph := aevalOverSubalgebra_injective hBL hG (by rw [map_mul, map_mul, he])
  rw [← map_mul, ← map_mul, this]

end
end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end EvalAlongAlgHomNorms

section NearAlgHomExtension

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace AdditiveSystems
open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra k Ω}

theorem exists_algHom_centerSubalgebra_extending_near {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1)
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) (α : Fin N → Ω)
    (hα : ∀ i, ‖α i - a i‖ < 1) :
    ∃ P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω,
      (∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) (b : B), (f : Ω) = b → P f = φ b) ∧
      (∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) i, (f : Ω) = a i → P f = α i) ∧
      (∀ f, ‖P f - f‖ < 1) := by
  classical
  have ha1 := norm_eq_one_of_isGaussTuple hG
  let V : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) → Ω := fun f =>
    evalAlongAlgHom φ α (Classical.choose (exists_eq_div_aevalOverSubalgebra f.2)) / evalAlongAlgHom φ α (Classical.choose (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2)))
  have hV : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph →
      V f = evalAlongAlgHom φ α pg / evalAlongAlgHom φ α ph := by
    intro f pg ph hh hf
    have hs := Classical.choose_spec (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2))
    exact evalAlongAlgHom_div_eq_of_div_eq hBL hB1 hG φ hφ α hα hs.1 hh (hs.2.symm.trans hf)
  have n1 : ‖aevalOverSubalgebra B a 1‖ = 1 := by rw [map_one, norm_one]
  have nmul : ∀ {p q : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → ‖aevalOverSubalgebra B a q‖ = 1 →
      ‖aevalOverSubalgebra B a (p * q)‖ = 1 := fun hp hq => by rw [map_mul, norm_mul, hp, hq, one_mul]
  have ne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → aevalOverSubalgebra B a p ≠ 0 := fun hp h => by
    rw [h, norm_zero] at hp; exact zero_ne_one hp
  have qne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → evalAlongAlgHom φ α p ≠ 0 := fun hp h => by
    have := norm_evalAlongAlgHom_eq_one ha1 hB1 φ hφ α hα hp; rw [h, norm_zero] at this; exact zero_ne_one this
  let P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω :=
    { toFun := V
      map_one' := by
        rw [hV 1 1 1 n1 (by rw [map_one, div_one]; rfl), map_one, div_one]
      map_mul' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_aevalOverSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f * g) (pf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_mul, hf, hg, map_mul, map_mul, div_mul_div_comm]), map_mul, map_mul,
          div_mul_div_comm]
      map_zero' := by
        rw [hV 0 0 1 n1 (by rw [map_zero, zero_div]; rfl), map_zero, zero_div]
      map_add' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_aevalOverSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f + g) (pf * qg + qf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_add, hf, hg, div_add_div _ _ (ne0 hqf) (ne0 hqg), map_add, map_mul, map_mul,
            map_mul]), div_add_div _ _ (qne0 hqf) (qne0 hqg), map_add, map_mul, map_mul, map_mul]
      commutes' := by
        intro c
        rw [hV _ (C (algebraMap k B c)) 1 n1 (by rw [map_one, div_one, aevalOverSubalgebra_C]; rfl), map_one, div_one,
          evalAlongAlgHom_C, AlgHom.commutes] }
  refine ⟨P, fun f b hfb => ?_, fun f i hfi => ?_, fun f => ?_⟩
  · show V f = φ b
    rw [hV f (C b) 1 n1 (by rw [map_one, div_one, aevalOverSubalgebra_C]; exact hfb), map_one, div_one, evalAlongAlgHom_C]
  · show V f = α i
    rw [hV f (X i) 1 n1 (by rw [map_one, div_one, aevalOverSubalgebra_X]; exact hfi), map_one, div_one, evalAlongAlgHom, eval₂Hom_X']
  · obtain ⟨pg, ph, hh, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
    show ‖V f - f‖ < 1
    rw [hV f pg ph hh hf, hf]
    have hq := norm_evalAlongAlgHom_eq_one ha1 hB1 φ hφ α hα hh
    rw [div_sub_div _ _ (qne0 hh) (ne0 hh), norm_div, norm_mul, hq, hh, mul_one, div_one]
    have e : evalAlongAlgHom φ α pg * aevalOverSubalgebra B a ph - evalAlongAlgHom φ α ph * aevalOverSubalgebra B a pg =
        (evalAlongAlgHom φ α pg - aevalOverSubalgebra B a pg) * aevalOverSubalgebra B a ph + aevalOverSubalgebra B a pg * (aevalOverSubalgebra B a ph - evalAlongAlgHom φ α ph) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hh, mul_one]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 hB1 φ hφ α hα pg
    · rw [norm_mul, norm_sub_rev]
      calc ‖aevalOverSubalgebra B a pg‖ * ‖evalAlongAlgHom φ α ph - aevalOverSubalgebra B a ph‖ ≤ 1 * ‖evalAlongAlgHom φ α ph - aevalOverSubalgebra B a ph‖ :=
            mul_le_mul_of_nonneg_right (norm_aevalOverSubalgebra_le_one ha1 hB1 pg) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 hB1 φ hφ α hα ph

end
end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end NearAlgHomExtension

end NearAlgHomExtension

section PointsNearAutomorphismExtend

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem tuple_mem_centerSubalgebraAdjoin (i : Fin N) : a i ∈ centerSubalgebraSupAdjoin X.C₁ a :=
  le_centerSubalgebra _ _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ X.C₁.R ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem pointsNearAutExtend (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω)
    (hGI : IsGenericAtIdentity (X := X) (Y := Y)) (hEq : DomainEquivariant (X := X) (Y := Y)) : PointsNearAutExtend (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S₂ hRa hS₂ j hj hja τ hτ P' hP'
  obtain ⟨-, -, -, -, hE0, -, hGen, -, -, -, -, -, -, -, hGa, -, -, -, -, ⟨hG₀, hBI⟩, -, -, hMo, hC2⟩ := id hH
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hE : D.E0 (mapByAut Z j (ChartDynamics.identityPoint Z)) := by
    rw [hE0]; exact ⟨j, hj, hja, fun f => rfl, fun i => rfl⟩
  have hg0 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := hGI Z D J R₀ A₀ hH
  have hgj := isGenericParam_map_aut Z j hj _ _ hg0
  have hDeq := (Desingularization.HenselianFunctions.disc_independent_of_param (ChartDynamics.Point Z) (Fin X.e → Ω) D).1 _ _ _ hE (by rw [hGen]; exact hτ)
    (by rw [hGen]; exact hgj)
  rw [hDeq] at hP'
  obtain ⟨P'', hP'', eP'⟩ := hEq Z D J R₀ A₀ hH j hj hja _ hg0 P' hP'
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ _ R₀ hG₀
  obtain ⟨π, hπ, h1, ha, -⟩ := (hBI S₀ hS₀ P'').mp hP''
  have hC2S : X.C₂.R ≤ S₀ := fun f hf => hRS₀ (hC2 hf)
  let φ : X.C₂.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion hC2S)
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => norm_lt_one_of_normValuation_lt_one (hπ.normValuation_sub_lt_one _)
  let α : Fin N → Ω := fun i => P''.1 ⟨a i, tuple_mem_centerSubalgebraAdjoin i⟩
  have hα : ∀ i, ‖α i - a i‖ < 1 := fun i => ha i _ rfl
  obtain ⟨P₂, hP₂b, hP₂a, hP₂c⟩ := exists_algHom_centerSubalgebra_extending_near (B := X.C₂.R) (fun f hf => mem_of_mem_centerRing X.C₂ f hf)
    (fun f hf => norm_le_one_of_normValuation_le_one (normValuation_le_one_of_mem_centerRing X.C₂ f hf)) hGK φ hφ α hα
  obtain ⟨C', hC', -, hG', -⟩ := hP1 K X.C₂ N a hGK
  have hC'S : C'.R ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂]; rw [hC'] at hf; exact mem_localHenselization_of_mem _ _ (fun c hc => le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType c hc))) f hf
  have hS₂C : (S₂ : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS₂, hC']
  let π₀ : C'.R →ₐ[k] Ω := P₂.comp (Subalgebra.inclusion (le_of_eq hC'))
  obtain ⟨⟨S', hS', -, hS'1, -⟩, -⟩ := hLF _ _ C' (hG' _ X.secondChart_isCenterOfFiniteType)
  have hS1 : ∀ f ∈ S₂, ‖f‖ ≤ 1 := fun f hf => by
    have : f ∈ S' := by rw [← SetLike.mem_coe, hS', ← hS₂C]; exact hf
    exact norm_le_one_of_normValuation_le_one (hS'1 f this)
  have h0c : ∀ f : C'.R, ‖π₀ f - f‖ < 1 := fun f => hP₂c (Subalgebra.inclusion (le_of_eq hC') f)
  have hL := hPointsExtend _ _ C' (hG' _ X.secondChart_isCenterOfFiniteType) (isFull_adjoinTuple X.vff.1.1 X.full hGK) S₂ hC'S hS₂C
  obtain ⟨π₂, ⟨hπ₂p, hπ₂e⟩, -⟩ := hL.1 π₀ ⟨fun f => by
    have e : π₀ f = (π₀ f - f) + f := by ring
    rw [e]
    exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h0c f).le (hS1 _ (hC'S f.2))),
      fun hf => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h0c f) hf)⟩, fun i => i.elim0⟩
  have hπ₂c' : ∀ f : S₂, ‖π₂ f - f‖ < 1 :=
    (hL.2.1 S₂.val ⟨fun f => ⟨hS1 _ f.2, id⟩, fun i => i.elim0⟩ π₂ hπ₂p).1 fun f => by
      have := h0c f
      rw [← hπ₂e] at this
      exact this
  have hval : ∀ (f : S₂) (f₂ : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = f₂ → π₂ f = P₂ f₂ := by
    intro f f₂ e
    have hf' : (f₂ : Ω) ∈ C'.R := by rw [hC']; exact f₂.2
    have q : f = Subalgebra.inclusion hC'S ⟨f₂, hf'⟩ := Subtype.ext e
    rw [q, ← AlgHom.comp_apply, hπ₂e]
    rfl
  have hpt : IsCentredPoint S₂ X.C₂.x π₂ := by
    refine ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩
    · have e : π₂ f = (π₂ f - f) + f := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπ₂c' f).le (hS1 _ f.2))
    · have e : π₂ f = (π₂ f - f) + f := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπ₂c' f) hf)
    · have hx2 : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
      have hxa : X.C₂.x i ∈ centerSubalgebraSupAdjoin X.C₂ a := le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) hx2)
      rw [hval f ⟨_, hxa⟩ hf, hP₂b ⟨_, hxa⟩ ⟨_, hx2⟩ rfl]
      have := normValuation_map_monomial_of_isInUnitBall R₀ S₀ hRS₀ π hπ ⟨X.C₂.x i, hC2S hx2⟩ (hMo i)
      exact norm_eq_of_normValuation_eq this
  have hcomp : π₂.comp (Subalgebra.inclusion hRa) = P''.1 := by
    refine centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · have hf2 : (f : Ω) ∈ X.C₂.R := (X.h₂ true).le.1.1 hf
      have hfa : (f : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) hf2)
      rw [AlgHom.comp_apply, hval _ ⟨_, hfa⟩ rfl, hP₂b ⟨_, hfa⟩ ⟨_, hf2⟩ rfl,
        h1 f ⟨f, hC2S hf2⟩ rfl]
      rfl
    · have hfa : (f : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := by
        rw [hf]; exact le_centerSubalgebra _ _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _)
          (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [AlgHom.comp_apply, hval _ ⟨_, hfa⟩ rfl, hP₂a ⟨_, hfa⟩ i hf]
      show P''.1 ⟨a i, tuple_mem_centerSubalgebraAdjoin i⟩ = P''.1 f
      congr 1; exact Subtype.ext hf.symm
  refine ⟨(j : Ω →ₐ[k] Ω).comp π₂, isCentredPoint_comp_of_norm_eq hpt j hj, ?_, fun f => ?_⟩
  · rw [eP']
    refine AlgHom.ext fun x => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    show j (π₂ (Subalgebra.inclusion hRa x)) = j (P''.1 x)
    rw [← AlgHom.comp_apply π₂, hcomp]
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_sub, hj]
    exact hπ₂c' f

end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end PointsNearAutomorphismExtend

section AdditiveSystemSolvability

open MvPolynomial
universe u
namespace Desingularization.LogResolution.PushedBall
namespace StableToricRefinement
namespace FamilyEquivariance
namespace AdditiveSystems
variable {F : Type u} [Field F]

theorem additiveSystemEval_matrix_mul (p D : ℕ) {e : ℕ} (M : Matrix (Fin e) (Fin e) F) (A : Fin e → Fin e → ℕ → F) (x : Fin e → F)
    (l : Fin e) : additiveSystemEval p D (fun l j i => ∑ m, M l m * A m j i) x l = ∑ m, M l m * additiveSystemEval p D A x m := by
  unfold additiveSystemEval
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem totalDegree_sum_le {e' : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin e') F) {d : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  rw [Finset.sum_insert ha]
  exact (totalDegree_add _ _).trans (max_le (h a (Finset.mem_insert_self a s))
    (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem exists_additiveSystemEval_eq_of_leading_one [IsAlgClosed F] (p D : ℕ) (hp : 2 ≤ p) {e : ℕ} (A : Fin e → Fin e → ℕ → F)
    (hlead : ∀ l j, A l j D = if l = j then 1 else 0) (y : Fin e → F) :
    ∃ x : Fin e → F, ∀ l, additiveSystemEval p D A x l = y l := by
  classical
  have hsplit : ∀ (x : Fin e → F) l, additiveSystemEval p D A x l =
      x l ^ p ^ D + ∑ j, ∑ i ∈ Finset.range D, A l j i * x j ^ p ^ i := by
    intro x l
    unfold additiveSystemEval
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, hlead, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  let g : Fin e → MvPolynomial (Fin e) F := fun l => ∑ j, ∑ i ∈ Finset.range D, C (A l j i) * X j ^ p ^ i
  rcases Nat.eq_zero_or_pos D with hD | hD
  · refine ⟨y, fun l => ?_⟩
    rw [hsplit, hD]; simp
  have hg : ∀ l, (g l).totalDegree < p ^ D := by
    intro l
    have hle : (g l).totalDegree ≤ p ^ (D - 1) := by
      refine totalDegree_sum_le _ _ fun j _ => totalDegree_sum_le _ _ fun i hi => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, totalDegree_X_pow]
      exact Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)
    exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right hp (by omega))
  obtain ⟨x, hx⟩ := Desingularization.HenselianFunctions.Stability.PowerSumForms.BoxMonomials.exists_eval_xPowAdd_eq (q := p ^ D) g hg y
  refine ⟨x, fun l => ?_⟩
  rw [hsplit, ← hx l, Desingularization.HenselianFunctions.Stability.PowerSumForms.BoxMonomials.xPowAdd]
  simp [g]

theorem additiveSystemsSolvable [IsAlgClosed F] (p : ℕ) (hp : 2 ≤ p) : AdditiveSystemsSolvable p F := by
  classical
  intro e D A hdet y
  let L : Matrix (Fin e) (Fin e) F := Matrix.of fun l j => A l j D
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet
  let A' : Fin e → Fin e → ℕ → F := fun l j i => ∑ m, L⁻¹ l m * A m j i
  have hlead : ∀ l j, A' l j D = if l = j then 1 else 0 := by
    intro l j
    have : (L⁻¹ * L) l j = A' l j D := by rw [Matrix.mul_apply]; rfl
    rw [← this, Matrix.nonsing_inv_mul _ hu, Matrix.one_apply]
  obtain ⟨x, hx⟩ := exists_additiveSystemEval_eq_of_leading_one p D hp A' hlead (L⁻¹.mulVec y)
  refine ⟨x, fun l => ?_⟩
  have hA : A = fun m j i => ∑ l', L m l' * A' l' j i := by
    funext m j i
    simp only [A', Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ l', L m l' * L⁻¹ l' k = (L * L⁻¹) m k := fun k => by rw [Matrix.mul_apply]
    simp only [← Finset.sum_mul, this, Matrix.mul_nonsing_inv _ hu, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hA, additiveSystemEval_matrix_mul]
  simp only [hx]
  rw [show ∑ m, L l m * L⁻¹.mulVec y m = (L.mulVec (L⁻¹.mulVec y)) l from rfl, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end AdditiveSystemSolvability

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem familySolvable_of_solutionsPreserveGeneric (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω)
    (hGS : AdditiveSystems.SolutionsPreserveGeneric (X := X) (Y := Y)) (hGI : IsGenericAtIdentity (X := X) (Y := Y))
    (hEq : DomainEquivariant (X := X) (Y := Y)) : FamilySolvable (X := X) (Y := Y) := by
  have hPN := AdditiveSystems.pointsNearAutExtend hP1 hLF hPointsExtend hGI hEq
  intro Z D J R₀ A₀ hH t ht g hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hAC, -, -, hp, -⟩ := id hH
  haveI : IsAlgClosed Ω := hAC
  have hSys : AdditiveSystems.AdditiveSystemsSolvable p Ω := AdditiveSystems.additiveSystemsSolvable p hp.two_le
  exact ⟨fun P hP => AdditiveSystems.exists_isAdditiveSystemSolution_mapByFamily hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG P hP,
    fun Q hQ => AdditiveSystems.exists_isAdditiveSystemSolution_mapByFamily_symm hP1 hLF hSys hGS hPN hGI Z D J R₀ A₀ hH t ht g hG Q hQ⟩

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
