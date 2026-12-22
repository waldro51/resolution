module

public import Desingularization.LogResolution.StableChartRefinement.InvariantHenselizationExistence
public import Desingularization.LogResolution.StableChartRefinement.FamilyMapsUnitBalls
public import Desingularization.LogResolution.StableChartRefinement.MapPointByAutomorphism
public import Desingularization.LogResolution.StableChartRefinement.CompatibleAutomorphism
public import Desingularization.LogResolution.StableChartRefinement.PointExtensionNear

@[expose] public section

section StableIsometricExtension

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

def IsStableIsometricExtension (Z : GaussExtension Y) (t : Fin n) (g₁ : Ω ≃ₐ[k] Ω) : Prop := (∀ y, ‖g₁ y‖ = ‖y‖) ∧
  (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g₁ f = (Y.FF₁ t).g f) ∧ (∀ i, g₁ (Z.b i) = Z.b i) ∧
  MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g₁

variable {Z : GaussExtension Y} {t : Fin n} {g₁ : Ω ≃ₐ[k] Ω}

theorem apply_append_familyParams_eq (hg : IsStableIsometricExtension Z t g₁) (i : Fin (N + X.e)) : g₁ (Fin.append a Y.c i) = Fin.append a Y.c i := by
  have hm : Fin.append a Y.c i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
    (le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  rw [hg.2.1 _ hm]
  exact (Y.FF₁ t).apply_param_eq i

theorem norm_symm_apply_eq_of_isStableIsometricExtension (hg : IsStableIsometricExtension Z t g₁) : ∀ y, ‖g₁.symm y‖ = ‖y‖ := fun y => by
  rw [← hg.1 (g₁.symm y), AlgEquiv.apply_symm_apply]

theorem nonempty_invariantHenselization (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y) (t : Fin n)
    (g₁ : Ω ≃ₐ[k] Ω) (hg : IsStableIsometricExtension Z t g₁) : Nonempty (ChartDynamics.CompatibleAutomorphisms.InvariantHenselization Z g₁) := by
  have hw := ChartDynamics.CompatibleAutomorphisms.normValuation_algebraMap_eq_one hB
  obtain ⟨C, hC, -, hG, -⟩ := existsProductChart hw Z.Qb.fieldRange Z.R₁ _ (Fin.append a Y.c) (ChartDynamics.CompatibleAutomorphisms.isGaussTuple_append_over_extendedPoint Z)
  have hG' := hG _ Z.chart_isCenterOfFiniteType
  obtain ⟨H⟩ := LocalHenselization.nonempty_henselizationSubalgebra (chartHenselizationClosed_of_chartIsIntegrallyClosed hw (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw)) C hG'
    (B := centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)) (by rw [hC, centerSubalgebra_centerSubalgebra])
  let S := H.S
  have hS := H.coe
  have hCS : centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) ≤ S := H.le_subalgebra
  have hle := H.le_one
  have hinv := H.inv
  have hl : IsUniformlyNearId Y.pushedGround g₁ := by
    obtain ⟨ρ, h1, h2⟩ := (Y.FF₁ t).isUniformlyNearId_toAlgEquiv
    refine ⟨ρ, h1, fun c hc => ?_⟩
    rw [hg.2.1 c ((le_sup_left : Y.Q.fieldRange ≤ _) (movedGround_subset_fieldRange Y.Q c hc))]
    exact h2 c hc
  have hsub : Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) ≤
      Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) :=
    sup_le_sup_left (Algebra.adjoin_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
  have hRS : centerSubalgebraSupAdjoin Z.R₁ a ≤ S := by
    rintro f ⟨p, hp, q, hq, h1, e⟩
    exact hCS ⟨p, hsub hp, q, hsub hq, h1, e⟩
  have hgS : ∀ f ∈ S, g₁ f ∈ S :=
    ChartDynamics.CompatibleAutomorphisms.map_mem_subalgebra_of_isUniformlyNearId H g₁ hg.1 hl (apply_append_familyParams_eq hg) (fun f hf => (hg.2.2.2.1 f hf).1)
  have hgS' : ∀ f ∈ S, g₁.symm f ∈ S :=
    ChartDynamics.CompatibleAutomorphisms.map_mem_subalgebra_of_isUniformlyNearId H g₁.symm (norm_symm_apply_eq_of_isStableIsometricExtension hg) (hl.symm hg.1)
      (fun i => (g₁.symm_apply_eq).2 (apply_append_familyParams_eq hg i).symm) (fun f hf => (hg.2.2.2.1 f hf).2)
  refine ⟨⟨S, hS, C, hC, hCS, hRS, fun f hf => ?_, fun f hf h1 => hinv f hf ?_, hgS, hgS', hG',
    isFull_adjoinTuple Z.isValuedFunctionFieldOverGround_extendedPoint.1.1 Z.isFull_extendedPoint_fieldRange (ChartDynamics.CompatibleAutomorphisms.isGaussTuple_append_over_extendedPoint Z)⟩⟩
  · have := hle f hf
    change ‖f‖₊ ≤ 1 at this
    exact_mod_cast this
  · change ‖f‖₊ = 1
    exact Subtype.ext h1

theorem movesBoundaryByUnits_of_isStableIsometricExtension {g : Ω ≃ₐ[k] Ω} (hg : IsStableIsometricExtension Z t g₁) (E : ChartDynamics.CompatibleAutomorphisms.InvariantHenselization Z g) : E.MovesBoundaryByUnits g₁ := by
  intro i
  have hx := Z.R₁.monomialCoords_ne_zero i
  refine ⟨g₁ (Z.R₁.x i) / Z.R₁.x i, ?_, ?_, ?_⟩
  · have h := hg.2.2.2.2 i
    have : g₁ (Z.R₁.x i) / Z.R₁.x i ∈ (E.S : Set Ω) := by
      rw [E.hS]
      exact h
    exact this
  · rw [norm_div, hg.1, div_self (norm_ne_zero_iff.2 hx)]
  · rw [mul_div_cancel₀ _ hx]

theorem movesBoundaryByUnits_symm_of_isStableIsometricExtension {g : Ω ≃ₐ[k] Ω} (hg : IsStableIsometricExtension Z t g₁) (E : ChartDynamics.CompatibleAutomorphisms.InvariantHenselization Z g) (hS' : ∀ f ∈ E.S, g₁.symm f ∈ E.S) :
    E.MovesBoundaryByUnits g₁.symm := by
  intro i
  obtain ⟨w, hw, hw1, he⟩ := movesBoundaryByUnits_of_isStableIsometricExtension hg E i
  have hw1' : ‖g₁.symm w‖ = 1 := by
    rw [norm_symm_apply_eq_of_isStableIsometricExtension hg]
    exact hw1
  have hw0 : g₁.symm w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw1'
    exact zero_ne_one hw1'
  refine ⟨(g₁.symm w)⁻¹, E.inv _ (hS' _ hw) hw1', by rw [norm_inv, hw1', inv_one], ?_⟩
  have h2 : Z.R₁.x i = g₁.symm (Z.R₁.x i) * g₁.symm w := by
    rw [← map_mul, ← he, AlgEquiv.symm_apply_apply]
  rw [eq_mul_inv_iff_mul_eq₀ hw0]
  exact h2.symm

end
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end StableIsometricExtension

section LiesOverFamilyMap

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem centerSubalgebraAdjoin_le_append_familyParams (Z : GaussExtension Y) : centerSubalgebraSupAdjoin Z.R₁ a ≤ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) := by
  rintro f ⟨p, hp, q, hq, h1, e⟩
  have hsub : Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) ≤
      Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) :=
    sup_le_sup_left (Algebra.adjoin_mono (by
      rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
  exact ⟨p, hsub hp, q, hsub hq, h1, e⟩

theorem liesOver_compAutomorphism_mapByFamily (Z : GaussExtension Y) (t : Fin n) (bb : Bool) {g : Ω ≃ₐ[k] Ω} (E : ChartDynamics.CompatibleAutomorphisms.InvariantHenselization Z g)
    (h₁ : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h₁ f ∈ E.S)
    (hQh : ∀ f' : adjoinTuple K ![Y.u], h₁ (Y.Q f') = (if bb then (Y.FF₁ t).g else (Y.FF₁ t).g.symm) (Y.Q f'))
    (ha : ∀ i, h₁ (a i) = a i) (hv : ∀ i, h₁ (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i)
    (S₂ : Subalgebra k Ω) (hS₂ : (S₂ : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (hRa2 : centerSubalgebraSupAdjoin X.C₁ a ≤ S₂)
    (ρ : S₂ →ₐ[k] Ω) (hρ : IsCentredPoint S₂ X.C₂.x ρ)
    (hρQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : S₂), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → ρ f' = Y.Q f)
    (hρa : ∀ i (f' : S₂), (f' : Ω) = a i → ρ f' = a i) (hρv : ∀ f, ρ f ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a))
    (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) (hσ' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ))
    (P : ChartDynamics.Point Z) (hP : ChartDynamics.LiesOver Z (E.restrictToAdjoin σ) P) (hl : P.1 ∈ X.Lev 1) :
    ChartDynamics.LiesOver Z (E.restrictToAdjoin (E.compAutomorphism h₁ hh σ)) (mapByFamily Z bb t P) := by
  have hC12 : ∀ f ∈ X.C₁.R, f ∈ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 hf
  have hC23 : ∀ f ∈ X.C₂.R, f ∈ X.C₃.R := fun f hf => (X.h₃ true).le.1.1 hf
  have hρS : ∀ f : S₂, ρ f ∈ E.S := fun f => by
    rw [← SetLike.mem_coe, E.hS]; exact localHenselization_mono _ (centerSubalgebraAdjoin_le_append_familyParams Z) (hρv f)
  let τ : S₂ →ₐ[k] Ω := σ.comp (AlgHom.codRestrict ρ E.S hρS)
  have hτv : ∀ f, τ f = σ ⟨ρ f, hρS f⟩ := fun f => rfl
  let eu : ∀ f₀ : Ω, f₀ ∈ X.C₂.R → adjoinTuple K ![Y.u] := fun f₀ hf =>
    ⟨f₀, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₂ f₀ hf)⟩
  let eb : ∀ f₀ : Ω, f₀ ∈ X.C₂.R → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun f₀ hf =>
    ⟨f₀, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (eu f₀ hf).2⟩
  have hQb : ∀ f₀ (hf : f₀ ∈ X.C₂.R), Z.Qb (eb f₀ hf) = Y.Q (eu f₀ hf) := fun f₀ hf => Z.Qb_Q _ _ rfl
  have hR1 : ∀ f₀ (hf : f₀ ∈ X.C₂.R), Y.Q (eu f₀ hf) ∈ centerSubalgebraSupAdjoin Z.R₁ a := fun f₀ hf => by
    rw [← hQb f₀ hf]; exact le_centerSubalgebra _ _ ((le_sup_left : Z.R₁.R ≤ _) (Z.above (eb f₀ hf) (hC23 _ hf)).1)
  have hτQ : ∀ (f : S₂) (hf : (f : Ω) ∈ X.C₂.R), τ f = E.restrictToAdjoin σ ⟨_, hR1 _ hf⟩ := fun f hf => by
    rw [hτv, ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.restrictToAdjoin_apply]; exact congrArg σ (Subtype.ext (hρQ (eu _ hf) f hf rfl))
  have hinv : ∀ e ∈ Z.R₁.R, normValuation Ω e = 1 → e⁻¹ ∈ centerSubalgebraSupAdjoin Z.R₁ a := fun e he we =>
    ⟨1, one_mem _, e, le_sup_left (a := Z.R₁.R) he, we, by rw [one_div]⟩
  have hτ : IsCentredPoint S₂ X.C₂.x τ := by
    refine ⟨fun f => ⟨(hσ.1 _).1, fun hf => (hσ.1 _).2 ((hρ.1 f).2 hf)⟩, fun i f hf => ?_⟩
    have hfx : (f : Ω) ∈ X.C₂.R := hf ▸ (X.C₂.x_mem i).1
    rw [hτQ f hfx]
    have hmono : Z.R₁.IsMonomial (Y.Q (eu _ hfx)) := by
      rw [← hQb (f : Ω) hfx]
      exact (Z.above _ (hC23 _ hfx)).2.2 (by show X.C₃.IsMonomial (f : Ω); rw [hf]; exact (X.h₃ true).le.2 i)
    rw [AutomorphismAction.norm_apply_eq_of_isMonomial Z.R₁ (centerSubalgebraSupAdjoin Z.R₁ a) (ChartDynamics.GaussStableDynamics.centerRing_chart_le_centerSubalgebraAdjoin Z) hinv (E.restrictToAdjoin σ) hσ' ⟨_, hR1 _ hfx⟩ hmono]
    have := hρ.2 i f hf
    rw [hρQ (eu _ hfx) f hfx rfl] at this
    exact this
  have hQeq : P.1 = τ.comp (Subalgebra.inclusion hRa2) := by
    refine centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · have hf2 := hC12 _ hf
      rw [hP.1.1 (eb _ hf2) f ⟨_, hR1 _ hf2⟩ hf rfl (hQb _ hf2).symm]
      show _ = τ (Subalgebra.inclusion hRa2 f)
      rw [hτQ _ hf2]
      rfl
    · rw [hP.1.2 i f ⟨a i, ChartDynamics.GaussStableDynamics.apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ hf rfl]
      show _ = σ ⟨ρ (Subalgebra.inclusion hRa2 f), hρS _⟩
      rw [ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.restrictToAdjoin_apply]
      exact congrArg σ (Subtype.ext (hρa i _ (by rw [Subalgebra.coe_inclusion]; exact hf)).symm)
  refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ hf₀ hf₁ => ?_⟩, fun i f hf => ?_⟩
  · have hf' : (f₀ : Ω) ∈ X.C₁.R := hf₀ ▸ hf
    have hm : (if bb then (FF t).g else (FF t).g.symm) f₀ ∈ S₂ := by
      rw [← SetLike.mem_coe, hS₂]
      cases bb
      · exact (X.g_mem t f₀ hf').2
      · exact (X.g_mem t f₀ hf').1
    have e3 := X.mφ_eq S₂ hRa2 hS₂ τ hτ bb t f₀ ⟨_, hm⟩ rfl
    rw [← hQeq] at e3
    let fu : adjoinTuple K ![Y.u] := ⟨f₀, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₁ f₀ hf')⟩
    have hind := Y.ind S₂ hS₂ ρ hρ hρQ hρa t fu hf' ⟨_, hm⟩
    have e4 : (f₁ : Ω) = Y.Q fu := by rw [hf₁]; exact Z.Qb_Q fu f hf₀.symm
    show X.mφ bb t P.1 f₀ = E.restrictToAdjoin (E.compAutomorphism h₁ hh σ) f₁
    rw [e3, ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.restrictToAdjoin_apply, ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.compAutomorphism_apply, hτv]
    congr 1; apply Subtype.ext
    show ρ ⟨_, hm⟩ = h₁ (f₁ : Ω)
    rw [e4, hQh]
    cases bb
    · exact (hind.2 rfl).symm
    · exact (hind.1 rfl).symm
  · show X.mφ bb t P.1 f₀ = E.restrictToAdjoin (E.compAutomorphism h₁ hh σ) f₁
    rw [(X.moves_apply_eq_of_mem_pointLevel_one _ hl i f₀ hf₀).2.1 bb t, hP.1.2 i f₀ f₁ hf₀ hf₁, ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.restrictToAdjoin_apply,
      ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.restrictToAdjoin_apply, ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.compAutomorphism_apply]
    congr 1; apply Subtype.ext
    show (f₁ : Ω) = h₁ (f₁ : Ω)
    rw [hf₁, ha]
  · show E.restrictToAdjoin (E.compAutomorphism h₁ hh σ) f = P.2 i
    rw [← hP.2 i f hf, ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.restrictToAdjoin_apply, ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.restrictToAdjoin_apply, ChartDynamics.CompatibleAutomorphisms.InvariantHenselization.compAutomorphism_apply]
    congr 1; apply Subtype.ext
    show h₁ (f : Ω) = f
    rw [hf, hv]

end
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end LiesOverFamilyMap

section PointsNearExtend

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

def PointsNearExtend : Prop := ∀ (Z : GaussExtension Y) (g : Ω ≃ₐ[k] Ω) (E : ChartDynamics.CompatibleAutomorphisms.InvariantHenselization Z g), IsLargeHahnField k Ω → CompleteSpace Ω →
  IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → ∀ (σ₀ : E.S →ₐ[k] Ω), E.IsPoint σ₀ → IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ₀) →
  ∀ (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω), IsInUnitBallOf Z.R₁.x (E.restrictToAdjoin σ₀) π → ∀ (t : Fin X.e → Ω),
    (∀ i, ‖t i - σ₀ (E.parameter i)‖ < 1) →
    ∃ σ, E.IsPoint σ ∧ E.restrictToAdjoin σ = π ∧ (∀ i, σ (E.parameter i) = t i) ∧ ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖σ f - σ₀ f‖ ≤ θ

theorem familyMapsUnitBalls_of_pointsNearExtend (hQP : ExistsPointOfHenselization (X := X) (Y := Y)) (hEN : PointsNearExtend (X := X) (Y := Y)) : FamilyMapsUnitBalls (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG Q Q' hQ hb
  obtain ⟨hLev, -, -, -, -, hE1, -, hb1, -, -, hB, hCo, hAΩ, hAk, hGa, -, -, hJ, -⟩ := id hH
  haveI := hCo; haveI := hAΩ; haveI := hAk
  rcases hb with rfl | ⟨π, π', hπ, ho, ho', hs⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  obtain ⟨g₁, hg₁⟩ := hJ t ht
  have hw := ChartDynamics.CompatibleAutomorphisms.normValuation_algebraMap_eq_one hB
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, -, -, -⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) (existsProductChart hw)
    (chartHenselizationClosed_of_chartIsIntegrallyClosed hw (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw)) hGK
  obtain ⟨ρ, hρ, hρQ, hρa, hρv⟩ := hQP Z D J R₀ A₀ hH S₂ hS₂'
  have hbQ : ChartDynamics.SameChartBall Z Q Q' := Or.inr ⟨π, π', hπ, ho, ho', hs⟩
  have hE : D.E1 Q := by rw [hE1]; exact hQ
  have hl : Q.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q hE (D.b1_equiv.refl Q); rw [hLev] at this; exact mem_pointLevel_one_of_mem_pointLevel_six this.1
  have hl' : Q'.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q' hE (by rw [hb1]; exact hbQ); rw [hLev] at this; exact mem_pointLevel_one_of_mem_pointLevel_six this.1
  obtain ⟨j, hj, -, hoj⟩ := hQ
  have e : π = (j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val := ChartDynamics.GaussStableDynamics.eq_of_liesOver Z π _ hπ.2 Q ho hoj
  subst e
  have hπ' := ChartDynamics.GaussStableDynamics.isCentredPoint_of_isInUnitBallOf hπ hs
  obtain ⟨E⟩ := nonempty_invariantHenselization hB Z t g₁ hg₁
  let σ₀ : E.S →ₐ[k] Ω := (j : Ω →ₐ[k] Ω).comp E.S.val
  have hσ₀ : ∀ f, σ₀ f = j (f : Ω) := fun f => rfl
  have h₀ : E.IsPoint σ₀ := ⟨fun f => ⟨by rw [hσ₀, hj]; exact E.le1 _ f.2, fun hf => by rw [hσ₀, hj]; exact hf⟩,
    fun i => Fin.elim0 i⟩
  have hr₀ : E.restrictToAdjoin σ₀ = (j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val := AlgHom.ext fun x => rfl
  have hr₀' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ₀) := hr₀ ▸ hπ
  obtain ⟨σ₁, h₁, hr₁, -, hcl⟩ := hEN Z g₁ E hB hCo hAΩ hAk σ₀ h₀ hr₀' π' (hr₀ ▸ hs) (fun i => σ₀ (E.parameter i))
    (fun i => by simp)
  have hr₁' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ₁) := hr₁ ▸ hπ'
  have hQR : ∀ f' : adjoinTuple K ![Y.u], Y.Q f' ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := fun f' =>
    (le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩
  have hua : Y.u ∈ Y.Q.fieldRange := ⟨⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
    (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩
  have g₁a : ∀ i, g₁ (a i) = a i := fun i => by
    have := apply_append_familyParams_eq hg₁ (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have g₁u : g₁ Y.u = Y.u := by
    rw [hg₁.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) hua), Y.pushedFamilies_apply_gaussVariable_eq.1 t]
  have g₁v := apply_variables_eq_of_fixes_gaussVars Z g₁ g₁u hg₁.2.2.1
  have key : ∀ (bb : Bool) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S), (∀ z, ‖h z‖ = ‖z‖) → E.MovesBoundaryByUnits h →
      (∀ f' : adjoinTuple K ![Y.u], h (Y.Q f') = (if bb then (Y.FF₁ t).g else (Y.FF₁ t).g.symm) (Y.Q f')) →
      (∀ i, h (a i) = a i) → (∀ i, h (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i) →
      ChartDynamics.SameChartBall Z (mapByFamily Z bb t Q) (mapByFamily Z bb t Q') := by
    intro bb h hh hi hr hQh hha hhv
    refine Or.inr ⟨E.restrictToAdjoin (E.compAutomorphism h hh σ₀), E.restrictToAdjoin (E.compAutomorphism h hh σ₁),
      ChartDynamics.CompatibleAutomorphisms.isCenteredPoint_restrictToAdjoin_compAutomorphism E h hh hi hr σ₀ h₀ hr₀', ?_, ?_,
      ChartDynamics.CompatibleAutomorphisms.isInUnitBallOf_compAutomorphism E h hh hr σ₀ σ₁ h₀ h₁ hr₀' (by rw [hr₀, hr₁]; exact hs) hcl⟩
    · exact liesOver_compAutomorphism_mapByFamily Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₀ h₀ hr₀' Q (hr₀ ▸ hoj) hl
    · exact liesOver_compAutomorphism_mapByFamily Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₁ h₁ hr₁' Q' (hr₁ ▸ ho') hl'
  exact ⟨key true g₁ E.gS hg₁.1 (movesBoundaryByUnits_of_isStableIsometricExtension hg₁ E) (fun f' => hg₁.2.1 _ (hQR f')) g₁a g₁v,
    key false g₁.symm E.gS' (norm_symm_apply_eq_of_isStableIsometricExtension hg₁) (movesBoundaryByUnits_symm_of_isStableIsometricExtension hg₁ E E.gS')
      (fun f' => symm_eq_automorphismFamily_symm (Y.FF₁ t) g₁ hg₁.1 hg₁.2.1 _ ⟨f', rfl⟩)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁a i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁v i).symm)⟩

end
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end PointsNearExtend

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem pointsNearExtend : PointsNearExtend (X := X) (Y := Y) := by
  intro Z g E hB hCo hAΩ hAk σ₀ h₀ h₀' π hs t ht
  haveI := hCo
  haveI := hAΩ
  haveI := hAk
  exact ChartDynamics.CompatibleAutomorphisms.exists_isPoint_extension_near hB E σ₀ h₀ h₀' π hs t ht

theorem familyMapsUnitBalls_of_existsPointOfHenselization (hQP : ExistsPointOfHenselization (X := X) (Y := Y)) : FamilyMapsUnitBalls (X := X) (Y := Y) :=
  familyMapsUnitBalls_of_pointsNearExtend hQP pointsNearExtend

end
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
