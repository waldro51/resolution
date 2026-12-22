module

public import Desingularization.LogResolution.StableChartRefinement.InvariantHenselization
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunction
public import Desingularization.LogResolution.StableChartRefinement.SecondChartRingHom
public import Desingularization.LogResolution.StableChartRefinement.ThetaMapConjugacy

@[expose] public section

section GroundPolynomialNear

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
noncomputable section

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_mem_map_presentedFunction_eq [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] {L : IntermediateField k Ω}
    (C : ValuationChart (normValuation Ω) L) (hG : C.IsCenterOfFiniteType κg) (hT : IsFull (normValuation Ω) L) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R)
    (σ : S →ₐ[k] Ω) (hσ : IsCentredPoint S ![] σ) {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A} {F : (A →+* Ω) → Ω} {a₀ : A}
    (hF : IsPresentedFunctionWithResidue gA I F a₀) (ψ : A →+* S) (hψ : Desingularization.HenselianFunctions.IsAdmissible I ((S.val : S →+* Ω).comp ψ))
    (hl : IsGround gA → ∃ ι : gA →+* κg, Function.Surjective ι ∧ ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : gA, ‖(ψ c : Ω) - (ι c : Ω)‖ ≤ ρ) :
    ∃ h : F ((S.val : S →+* Ω).comp ψ) ∈ S, σ ⟨_, h⟩ = F ((σ : S →+* Ω).comp ψ) :=
  presentedFunction_mem_and_point_apply_eq C hG hT S hS σ hσ.1 hF ψ hψ.2 hl

theorem exists_surjective_groundPolynomial_near {L : Type u} [Field L] {γ : Subfield L} {R : Subring L} {e : ℕ} {κ' : Subfield Ω}
    (χ : MvPolynomial (Fin e) R →+* Ω) (h1 : ∀ r : R, (r : L) ∈ γ → χ (MvPolynomial.C r) ∈ κ')
    (h2 : ∀ z ∈ κ', ∃ r : R, (r : L) ∈ γ ∧ χ (MvPolynomial.C r) = z) :
    ∃ ι : groundPolynomial γ R e →+* κ', Function.Surjective ι ∧ ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : groundPolynomial γ R e, ‖χ c - (ι c : Ω)‖ ≤ ρ := by
  refine ⟨(χ.comp (groundPolynomial γ R e).subtype).codRestrict κ' (by rintro ⟨_, r, hr, rfl⟩; exact h1 r hr), fun z => ?_,
    0, one_pos, fun c => by simp⟩
  obtain ⟨r, hr, e⟩ := h2 z z.2
  exact ⟨⟨_, r, hr, rfl⟩, Subtype.ext e⟩

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end GroundPolynomialNear

section EvalPointHom

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

variable {Z : GaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem letterMove_eq_secondPointMap [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (Q₀ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hU : Z.LiesUnder π Q₀)
    (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ) (b : centerSubring X.C₁) :
    X.mΘ true c Q₀ ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π))
        fun i => restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π) X.ν₂ * c i) b := by
  have e := eq_extendedSecondChartPoint_comp_of_liesUnder hB Z hGaussTupleAdjoin hGQ π Q₀ hU
  have hm := (X.mΘ_eq centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X) (secondChart_centerRing_le_centerSubalgebraAdjoin X) _ (isCentredPoint_extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π hπ)).1 true c hc
  rw [← hm, e]
  rfl

theorem secondChartRingHom_mem_subalgebra (E : InvariantHenselization Z g) (r : centerSubring X.C₂) : secondChartRingHom Y r ∈ E.S := by
  rw [secondChartRingHom_eq_extendedPoint Z r]
  exact E.adjoin_le (centerRing_chart_le_centerSubalgebraAdjoin Z (extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X r.2)))

theorem restrictToCenterSubring_extendedSecondChartPoint_eq [CompleteSpace Ω] (hB : IsLargeHahnField k Ω)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) (r : centerSubring X.C₂) :
    restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ (E.restrictToAdjoin σ)) r = σ ⟨secondChartRingHom Y r, secondChartRingHom_mem_subalgebra E r⟩ := by
  have hb : ((r : K) : Ω) ∈ X.C₂.R := r.2
  have hS : ((r : K) : Ω) ∈ secondChartAdjoin X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) hb
  show extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ _ ⟨((r : K) : Ω), _⟩ = _
  rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ _ _ hS, secondChartAdjoinPoint_of_mem_centerRing Z hGaussTupleAdjoin _ _ hb, InvariantHenselization.restrictToAdjoin_apply]
  congr 1
  apply Subtype.ext
  show Z.Qb _ = secondChartRingHom Y r
  rw [secondChartRingHom_eq_extendedPoint Z r]

theorem secondChartRingHom_secondScale_div_mem_chart (Z : GaussExtension Y) : secondChartRingHom Y X.ν₂ / Y.u ∈ Z.R₁.R := by
  have h3 : X.C₃.IsMonomial ((X.ν₃ : K) : Ω) := (X.h₃ true).mono
  have hν3 : ((X.ν₃ : K) : Ω) ≠ 0 := h3.ne_zero
  have hu0 : Y.u ≠ 0 := by
    intro h; have hn := nnnorm_gaussVariable Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  let f23 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, mem_adjoinTuple_of_mem_thirdChart Z X.ratio.1⟩
  let f3 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, mem_adjoinTuple_of_mem_thirdChart Z X.ν₃.2⟩
  let f2 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, mem_adjoinTuple_of_mem_secondChart Z _ X.ν₂.2⟩
  let fu : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩
  have hnu := Z.nu (f3 / fu) rfl
  have hprod : ∏ i, Z.R₁.x i ∈ Z.R₁.R := prod_mem fun i _ => (Z.R₁.x_mem i).1
  have hprod0 : ∏ i, Z.R₁.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Z.R₁.monomialCoords_ne_zero i
  have m1 : Z.Qb (f3 / fu) ∈ Z.R₁.R := by
    have := mul_mem hnu hprod
    rwa [div_mul_cancel₀ _ hprod0] at this
  have m2 : Z.Qb f23 ∈ Z.R₁.R := extendedPoint_mem_centerRing_chart Z X.ratio.1
  have key : f23 * (f3 / fu) = f2 / fu := by
    apply Subtype.ext
    show ((X.ν₂ : K) : Ω) / ((X.ν₃ : K) : Ω) * (((X.ν₃ : K) : Ω) / Y.u) = ((X.ν₂ : K) : Ω) / Y.u
    field_simp
  have e : secondChartRingHom Y X.ν₂ / Y.u = Z.Qb f23 * Z.Qb (f3 / fu) := by
    rw [← map_mul, key, map_div₀, secondChartRingHom_eq_extendedPoint Z X.ν₂]
    show _ = _ / Z.Qb ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩
    rw [extendedPoint_gaussVariable Z]
    rfl
  rw [e]
  exact mul_mem m2 m1

theorem secondScale_mul_div_mem_subalgebra (E : InvariantHenselization Z g) (i : Fin X.e) : secondChartRingHom Y X.ν₂ * (Y.c i / Y.u) ∈ E.S := by
  have e : secondChartRingHom Y X.ν₂ * (Y.c i / Y.u) = secondChartRingHom Y X.ν₂ / Y.u * Y.c i := by ring
  rw [e]
  exact mul_mem (E.adjoin_le (centerRing_chart_le_centerSubalgebraAdjoin Z (secondChartRingHom_secondScale_div_mem_chart Z))) (E.parameter i).2

def pointCodRestrict (E : InvariantHenselization Z g) : centerSubring X.C₂ →+* E.S := (secondChartRingHom Y).codRestrict E.S (secondChartRingHom_mem_subalgebra E)

def scaledParameter (E : InvariantHenselization Z g) (i : Fin X.e) : E.S := ⟨secondChartRingHom Y X.ν₂ * (Y.c i / Y.u), secondScale_mul_div_mem_subalgebra E i⟩

def evalPointHom (E : InvariantHenselization Z g) : MvPolynomial (Fin X.e) (centerSubring X.C₂) →+* E.S := eval₂Hom (pointCodRestrict E) (scaledParameter E)

theorem val_comp_evalPointHom_eq_evalPoint (E : InvariantHenselization Z g) : (E.S.val : E.S →+* Ω).comp (evalPointHom E) =
    Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalPointHom, Desingularization.HenselianFunctions.evalPoint, pointCodRestrict]
  · intro i; simp [evalPointHom, Desingularization.HenselianFunctions.evalPoint, scaledParameter]

theorem comp_evalPointHom_eq_evalPoint (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) : (σ : E.S →+* Ω).comp (evalPointHom E) =
    Desingularization.HenselianFunctions.evalPoint ((σ : E.S →+* Ω).comp (pointCodRestrict E)) (fun i => σ (scaledParameter E i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalPointHom, Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [evalPointHom, Desingularization.HenselianFunctions.evalPoint]

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end EvalPointHom

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

variable {Z : GaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem liesOver_compAutomorphism_thetaMap (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : IsCompatibleAutomorphism Z g) (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ)
    (hσ' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ)) (P : Point Z) (hP : LiesOver Z (E.restrictToAdjoin σ) P) (s : Fin X.e → Ω)
    (hs : ∀ i, σ (E.parameter i) = s i * P.2 0) (hsm : ∀ i, ‖s i‖₊ ≤ X.ρ) :
    LiesOver Z (E.restrictToAdjoin (E.compAutomorphism g E.gS σ)) (thetaMap Z true s P) := by
  have hgu : g Y.u = Y.u := by rw [hg.2.1 _ (gaussVariable_mem_adjoinTuple_embedding_fieldRange Y)]; exact Y.pushedFamilies_apply_gaussVariable_eq.2
  have hga : ∀ i, g (a i) = a i := fun i => by rw [hg.2.1 _ (tuple_mem_adjoinTuple_embedding_fieldRange Y i)]; exact theta_toAlgEquiv_apply_tuple Y i
  have hgv : ∀ i, g (allGaussVars Z i) = allGaussVars Z i := by
    intro i; rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact hgu
    · exact hg.2.2.1 l
  have hL : P.1 ∈ X.Lev 1 := pointLevel_subset_of_le X (by omega) (underPointMemLevelSix hB Z hGaussTupleAdjoin hGQ _ P.1 hσ' hP.1)
  have hσu : σ ⟨Y.u, E.adjoin_le (variables_mem_centerSubalgebraAdjoin Z 0)⟩ = P.2 0 := hP.2 0 ⟨allGaussVars Z 0, variables_mem_centerSubalgebraAdjoin Z 0⟩ rfl
  have hun : ‖P.2 0‖ = ‖Y.u‖ := by
    rw [← hP.2 0 ⟨allGaussVars Z 0, variables_mem_centerSubalgebraAdjoin Z 0⟩ rfl,
      norm_map_eq_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) (E.restrictToAdjoin σ) (fun f => (hσ'.1 f).1) hσ'.2 _ (variables_isMonomial Z 0)]
    simp [variables_zero]
  have hu0 : Y.u ≠ 0 := by
    intro h; have hn := nnnorm_gaussVariable Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  have hP0 : P.2 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hun; exact hu0 (norm_eq_zero.1 hun.symm)
  have ht : ∀ i, σ (scaledParameter E i) = ((σ : E.S →+* Ω).comp (pointCodRestrict E)) X.ν₂ * s i := by
    intro i
    have e : scaledParameter E i * ⟨Y.u, E.adjoin_le (variables_mem_centerSubalgebraAdjoin Z 0)⟩ = pointCodRestrict E X.ν₂ * E.parameter i := by
      apply Subtype.ext
      show secondChartRingHom Y X.ν₂ * (Y.c i / Y.u) * Y.u = secondChartRingHom Y X.ν₂ * Y.c i
      field_simp
    have e2 := congrArg σ e
    rw [map_mul, map_mul, hσu, hs i] at e2
    have e3 : σ (scaledParameter E i) * P.2 0 = (σ (pointCodRestrict E X.ν₂) * s i) * P.2 0 := by rw [e2]; ring
    exact mul_right_cancel₀ hP0 e3
  have hρ : restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ (E.restrictToAdjoin σ)) = (σ : E.S →+* Ω).comp (pointCodRestrict E) :=
    RingHom.ext fun r => restrictToCenterSubring_extendedSecondChartPoint_eq hB hGaussTupleAdjoin hGQ E σ r
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f f₀ f₁ hf hf₀ hf₁
    have hK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hf
    let b : centerSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
    have e₀ : f₀ = ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ := Subtype.ext hf₀.symm
    show X.mΘ true s P.1 f₀ = E.restrictToAdjoin (E.compAutomorphism g E.gS σ) f₁
    rw [e₀, letterMove_eq_secondPointMap hB Z hGaussTupleAdjoin hGQ (E.restrictToAdjoin σ) hσ' P.1 hP.1 s hsm b]
    let f' : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
    have hQb : (f₁ : Ω) = Y.Q f' := hf₁.trans (Z.Qb_Q f' f rfl)
    have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
      hg.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
    have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
      rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
    have hgf : g (f₁ : Ω) = X.T₂ true ((E.S.val : E.S →+* Ω).comp (evalPointHom E)) b := by
      rw [hQb, hgQ, hΘ, val_comp_evalPointHom_eq_evalPoint]
    have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
    obtain ⟨hmem, hσF⟩ := exists_mem_map_presentedFunction_eq E.C E.G E.full E.S (by rw [E.hS, E.hC]) σ hσ
      ((X.h₂ true).hf b ⟨b.1, h12 b.2⟩ rfl) (evalPointHom E) (by rw [val_comp_evalPointHom_eq_evalPoint]; exact isAdmissible_evalPoint_secondChartRingHom Z _ (norm_secondChartRingHom_secondScale_mul_div_le_one Y))
      (fun _ => exists_surjective_groundPolynomial_near ((E.S.val : E.S →+* Ω).comp (evalPointHom E))
        (fun r hr => by
          rw [val_comp_evalPointHom_eq_evalPoint]; simp only [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rw [secondChartRingHom_apply]
          exact ⟨_, by simpa [X.grΘ.1] using hr, rfl⟩)
        (by
          rintro _ ⟨c, hc, rfl⟩
          refine ⟨⟨⟨c, X.mem_of_mem_ground _ hc⟩, mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType _ hc⟩, by simpa [X.grΘ.1] using hc, ?_⟩
          rw [val_comp_evalPointHom_eq_evalPoint]; simp only [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rw [secondChartRingHom_apply]; rfl))
    rw [InvariantHenselization.restrictToAdjoin_apply, InvariantHenselization.compAutomorphism_apply]
    have e1 : (⟨g ((⟨(f₁ : Ω), E.adjoin_le f₁.2⟩ : E.S) : Ω), E.gS _ (E.adjoin_le f₁.2)⟩ : E.S) = ⟨_, hmem⟩ :=
      Subtype.ext hgf
    rw [e1, hσF, comp_evalPointHom_eq_evalPoint, hρ]
    have eT : (fun i => σ (scaledParameter E i)) = fun i => ((σ : E.S →+* Ω).comp (pointCodRestrict E)) X.ν₂ * s i := funext ht
    rw [eT]
  · intro i f₀ f₁ hf₀ hf₁
    show X.mΘ true s P.1 f₀ = E.restrictToAdjoin (E.compAutomorphism g E.gS σ) f₁
    rw [(X.moves_apply_eq_of_mem_pointLevel_one P.1 hL i f₀ hf₀).1 true s hsm, hP.1.2 i f₀ f₁ hf₀ hf₁, InvariantHenselization.restrictToAdjoin_apply, InvariantHenselization.restrictToAdjoin_apply,
      InvariantHenselization.compAutomorphism_apply]
    congr 1
    apply Subtype.ext
    show (f₁ : Ω) = g (f₁ : Ω)
    rw [hf₁, hga]
  · intro i f hf
    show E.restrictToAdjoin (E.compAutomorphism g E.gS σ) f = P.2 i
    rw [InvariantHenselization.restrictToAdjoin_apply, InvariantHenselization.compAutomorphism_apply, ← hP.2 i f hf, InvariantHenselization.restrictToAdjoin_apply]
    congr 1
    apply Subtype.ext
    show g (f : Ω) = f
    rw [hf, hgv]

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall
