module

public import Desingularization.LogResolution.StableChartRefinement.PushedChartConditions
public import Desingularization.LogResolution.HahnFieldEmbeddings.GivenByPresentedFunction

@[expose] public section

section NormPreservingFamilies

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

theorem normValuation_eq_nnnorm (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem exists_mul_eq_of_extendedPoint_mem_centerRing {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀)
    {f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b} (hf : Z.Qb f ∈ Z.R₁.R) :
    ∃ g h : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, g ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀) ∧
      h ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀) ∧ ‖Z.Qb h‖ = 1 ∧ f * h = g := by
  have hf' : Z.Qb f ∈ (Z.R₁.R : Set Ω) := hf
  rw [hG] at hf'
  obtain ⟨g', hg', h', hh', h1, he⟩ := hf'
  have hmap : Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) =
      (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)).map Z.Qb := Algebra.adjoin_image _ _ _
  rw [hmap] at hg' hh'
  obtain ⟨g, hg, rfl⟩ := hg'
  obtain ⟨h, hh, rfl⟩ := hh'
  have hn : ‖Z.Qb h‖ = 1 := by
    have : ‖Z.Qb h‖₊ = 1 := h1
    rw [← coe_nnnorm, this]; rfl
  refine ⟨g, h, hg, hh, hn, ?_⟩
  apply Z.Qb.toRingHom.injective
  have h0 : Z.Qb h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  show Z.Qb (f * h) = Z.Qb g
  have e : Z.Qb (f * h) = Z.Qb f * Z.Qb h := map_mul _ _ _
  rw [e, he]
  exact div_mul_cancel₀ (Z.Qb g) h0

theorem apply_mem_centerRing_of_mul_eq {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : IsImageCenterChart Z H₀ ϑ C') {f g h : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hg : g ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))
    (hh : h ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) (h1 : ‖ϑ h‖ = 1) (he : f * h = g) :
    ϑ f ∈ C'.R := by
  have hmap : Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) =
      (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)).map ϑ := Algebra.adjoin_image _ _ _
  show ϑ f ∈ (C'.R : Set Ω)
  rw [hR.1, hmap]
  have h0 : ϑ h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨ϑ g, ⟨g, hg, rfl⟩, ϑ h, ⟨h, hh, rfl⟩, ?_, ?_⟩
  · show ‖ϑ h‖₊ = 1
    exact NNReal.eq (by rw [coe_nnnorm]; exact h1)
  · rw [← he, map_mul, mul_div_cancel_right₀ _ h0]

theorem exists_preservesNormsOn_mem_centerRing {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      IsImageCenterChart Z H₀ ϑ C' → ϑ f ∈ C'.R ∧ ‖ϑ f‖ = ‖Z.Qb f‖ := by
  classical
  obtain ⟨g, h, hg, hh, h1, he⟩ := exists_mul_eq_of_extendedPoint_mem_centerRing hG hf
  refine ⟨{g, h}, fun ϑ hK C' hR => ?_⟩
  have kg : ‖ϑ g‖ = ‖Z.Qb g‖ := hK g (by simp)
  have kh : ‖ϑ h‖ = ‖Z.Qb h‖ := hK h (by simp)
  rw [h1] at kh
  refine ⟨apply_mem_centerRing_of_mul_eq hR hg hh kh he, ?_⟩
  have e1 : ‖ϑ f‖ * ‖ϑ h‖ = ‖ϑ g‖ := by rw [← norm_mul, ← map_mul, he]
  have e2 : ‖Z.Qb f‖ * ‖Z.Qb h‖ = ‖Z.Qb g‖ := by rw [← norm_mul, ← map_mul, he]
  rw [kh, mul_one] at e1
  rw [h1, mul_one] at e2
  rw [e1, e2, kg]

theorem exists_preservesNormsOn_family_mem_centerRing {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hF : ∀ i, Z.Qb (F i) ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      IsImageCenterChart Z H₀ ϑ C' → ∀ i, ϑ (F i) ∈ C'.R ∧ ‖ϑ (F i)‖ = ‖Z.Qb (F i)‖ := by
  classical
  choose H hH using fun i => exists_preservesNormsOn_mem_centerRing hG (F i) (hF i)
  refine ⟨Finset.univ.biUnion H, fun ϑ hK C' hR i => hH i ϑ (fun x hx => hK x ?_) C' hR⟩
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end NormPreservingFamilies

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

def identityPoint (X : ChartTower p K a FF ℓA) : centerSubring X.C₄ →+* Ω := K.val.toRingHom.comp (centerSubring X.C₄).subtype

def ofBaseField (Z : GaussExtension Y) (z : K) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨(z : Ω), (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) z.2)⟩

theorem norm_algebraMap_le_one (hB : IsLargeHahnField k Ω) (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hB.triv c hc).le

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := by
  intro h
  have := normValuation_gaussVariable Y
  rw [h, map_zero] at this
  exact (ne_of_lt Y.ru_pos) this

theorem norm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖ = Y.ru := by
  have h := normValuation_gaussVariable Y
  rw [normValuation_eq_nnnorm] at h
  rw [← coe_nnnorm, h]

theorem inv_gaussRadius_le_radius (Y : PushedValuationWithFamilies X) : (Y.ru : ℝ)⁻¹ ≤ X.ρ := by
  have h := Y.ru_gt
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  rw [inv_le_iff_one_le_mul₀ hr]
  exact_mod_cast h.le

theorem norm_identityPoint_le_one (r : centerSubring X.C₄) : ‖identityPoint X r‖ ≤ 1 := by
  have h1 : ‖((r : K) : Ω)‖₊ ≤ 1 := X.C₄.valuation_le_one r.2
  show ‖((r : K) : Ω)‖ ≤ 1
  exact_mod_cast h1

theorem isAdmissible_span_norm_lt_one_identityPoint : Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : centerSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) (identityPoint X) := by
  refine ⟨norm_identityPoint_le_one, fun z hz => ?_⟩
  refine Submodule.span_induction (fun q hq => hq) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
  · simp
  · rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  · rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_identityPoint_le_one q)) hx

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
