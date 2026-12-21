module

public import Desingularization.LogResolution.StableChartRefinement.DynamicsBallAndTransport
public import Desingularization.LogResolution.HahnFieldEmbeddings.MonomialBasisChange

@[expose] public section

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
