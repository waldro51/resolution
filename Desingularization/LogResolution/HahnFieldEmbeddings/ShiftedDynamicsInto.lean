module

public import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraAdjoin
public import Desingularization.LogResolution.StableChartRefinement.VariableMovesOnBallPoints
public import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraExtension
public import Desingularization.LogResolution.HahnFieldEmbeddings.PresentedValue
public import Desingularization.LogResolution.StableChartRefinement.HenselianFunctionsMapBall
public import Desingularization.LogResolution.HahnFieldEmbeddings.CenteredPointTranslate
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.CenterLocalization

@[expose] public section

section GenericSpecialization

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

private theorem gaussVariable_mem_adjoinTuple : Y.u ∈ adjoinTuple K ![Y.u] :=
  (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

private theorem gaussVariable_mem_adjoinTuple_gaussVars (Z : GaussExtension Y) : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple _ Z.b) gaussVariable_mem_adjoinTuple

private theorem extendedPoint_gaussVariable (Z : GaussExtension Y) : Z.Qb ⟨Y.u, gaussVariable_mem_adjoinTuple_gaussVars Z⟩ = Y.u :=
  (Z.Qb_Q ⟨Y.u, gaussVariable_mem_adjoinTuple⟩ _ rfl).trans (Y.Q_u _ rfl)

theorem genericSpecialization_norm_sub_gaussVariable_lt (Z : GaussExtension Y) (j : Fin Z.m) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hc : DynamicsHypotheses Z D H₀) : EventuallyAtGoodSpecializations Z j H₀ fun _ _ C' S => ∀ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π →
      ∀ z : S, (z : Ω) = Y.u → ‖π z - Y.u‖ < ‖Y.u‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hIF, -, -, -, hH₀⟩ := hc
  have huR : Y.u ∈ Z.R₁.R := mem_centerRing_of_isMultipleOfFullMonomial Z.R₁ _ (hIF 0)
  obtain ⟨e, he, we, cc, hcu⟩ := Z.mono.1
  obtain ⟨gu, Bu, hgu, nBu, tu⟩ := exists_preimage_mem_centerLocalization_image Z H₀ hH₀ _ huR
  obtain ⟨ge, Be, hge, nBe, te⟩ := exists_preimage_mem_centerLocalization_image Z H₀ hH₀ _ he
  classical
  refine ⟨{Bu, Be, ge}, fun c ϑ C' S hG hn => ?_⟩
  obtain ⟨hTh, ⟨hCR, hOK⟩, ⟨hr, hx⟩, -, -, -, -, hS⟩ := hG
  have nB : ∀ h ∈ ({Bu, Be, ge} : Finset _), ‖ϑ h‖ = ‖Z.Qb h‖ := hn
  have inj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  have gu_eq : gu = ⟨Y.u, gaussVariable_mem_adjoinTuple_gaussVars Z⟩ := inj (by rw [hgu, extendedPoint_gaussVariable])
  have ϑu : ϑ ⟨Y.u, gaussVariable_mem_adjoinTuple_gaussVars Z⟩ = Y.u := hTh.2 0 _ rfl
  have hCRs : ∀ f, f ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) → f ∈ C'.R := by
    intro f hf; rw [← SetLike.mem_coe, hCR]; exact hf
  have uC : Y.u ∈ C'.R := by
    have := tu ϑ (by rw [nB Bu (by simp), nBu]); rw [gu_eq, ϑu] at this; exact hCRs _ this
  have eC : ϑ ge ∈ C'.R := hCRs _ (te ϑ (by rw [nB Be (by simp), nBe]))
  have eN : ‖ϑ ge‖ = 1 := by
    rw [nB ge (by simp), hge]; change ‖e‖₊ = 1 at we; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) we; simpa using this
  choose fx hfx using hx
  have hprod : ∀ φ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω, φ (ge * ∏ i, fx i ^ cc (Fin.cast hr i)) =
      φ ge * ∏ i, φ (fx i) ^ cc (Fin.cast hr i) := by
    intro φ; rw [map_mul, map_prod]; simp only [map_zpow₀]
  have hrel : ⟨Y.u, gaussVariable_mem_adjoinTuple_gaussVars Z⟩ = ge * ∏ i, fx i ^ cc (Fin.cast hr i) := by
    apply inj
    rw [extendedPoint_gaussVariable, hprod, hge]
    refine hcu.trans ?_
    congr 1
    rw [← (finCongr hr).prod_comp fun j => Z.R₁.x j ^ cc j]
    exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).1]; rfl
  have umono : C'.IsMonomial Y.u := by
    refine ⟨ϑ ge, eC, by change ‖ϑ ge‖₊ = 1; exact NNReal.eq (by simpa using eN), fun i => cc (Fin.cast hr i), ?_⟩
    calc Y.u = ϑ ⟨Y.u, gaussVariable_mem_adjoinTuple_gaussVars Z⟩ := ϑu.symm
      _ = ϑ (ge * ∏ i, fx i ^ cc (Fin.cast hr i)) := by rw [hrel]
      _ = ϑ ge * ∏ i, C'.x i ^ cc (Fin.cast hr i) := by
        rw [hprod]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).2]
  intro π hπ z hz
  have hRS : C'.R ≤ S := fun f hf => by rw [← SetLike.mem_coe, hS]; exact LocalHenselization.mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hOK.2.2) hf
  have := norm_sub_lt_norm_of_isMonomial C' S hRS S.val π (fun f _ h1 => by
      have := IsInUnitBall.normValuation_sub_lt_one hπ f; simp only [Subalgebra.coe_val]; rw [h1]
      change ‖π f - f‖₊ < 1 at this; exact_mod_cast this)
    (fun i f hf => by
      have := hπ.2 i f hf; simp only [Subalgebra.coe_val]; rw [← hf] at this
      change ‖π f - f‖₊ < ‖(f : Ω)‖₊ at this; exact_mod_cast this) ⟨Y.u, hRS uC⟩ umono
  have ez : z = ⟨Y.u, hRS uC⟩ := Subtype.ext hz
  rw [ez]
  simpa using this

theorem genericSpecialization_norm_monomialCoords (Z : GaussExtension Y) (j₀ : Fin Z.m) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hc : DynamicsHypotheses Z D H₀) : EventuallyAtGoodSpecializations Z j₀ H₀ fun _ ϑ C' S => ∀ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π →
      ∀ j (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), Z.Qb f = Z.R₁.x j → ‖ϑ f‖ = ‖Z.R₁.x j‖ ∧ ϑ f ∈ C'.R ∧
        ∀ z : S, (z : Ω) = ϑ f → ‖π z - ϑ f‖ < ‖ϑ f‖ := by
  classical
  have inj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  let fx : Fin Z.R₁.r → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun j =>
    if h : ∃ f, Z.Qb f = Z.R₁.x j then h.choose else 0
  refine ⟨Finset.univ.image fx, fun c ϑ C' S hG hn => ?_⟩
  obtain ⟨-, -, ⟨hr, hx⟩, -, -, -, -, -⟩ := hG
  intro π hπ j f hf
  have hfx : fx j = f := by
    have h : ∃ f, Z.Qb f = Z.R₁.x j := ⟨f, hf⟩
    apply inj
    simp only [fx, dif_pos h]
    rw [h.choose_spec, hf]
  have hn' : ‖ϑ f‖ = ‖Z.R₁.x j‖ := by
    rw [← hf, ← hfx]; exact hn _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨f', hf'Q, hf'ϑ⟩ := hx (Fin.cast hr.symm j)
  have ej : Fin.cast hr (Fin.cast hr.symm j) = j := by ext; simp
  rw [ej] at hf'Q
  have ef : f' = f := inj (hf'Q.trans hf.symm)
  rw [ef] at hf'ϑ
  have hxC : ϑ f ∈ C'.R := hf'ϑ ▸ (C'.x_mem (Fin.cast hr.symm j)).1
  refine ⟨hn', hxC, fun z hz => ?_⟩
  have h2 := hπ.2 (Fin.cast hr.symm j) z (hz.trans hf'ϑ)
  rw [← hf'ϑ, hz] at h2
  change ‖π z - ϑ f‖₊ < ‖ϑ f‖₊ at h2
  exact_mod_cast h2

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end GenericSpecialization

section CenterRingHomAgreement

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

variable {A : Subalgebra k Ω}

theorem apply_centerRingHom_eq_of_comp_inclusion_eq (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (χ : A →ₐ[k] Ω) (Q : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (hχQ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A) (hf : (f : Ω) ∈ X.C₁.R), (f' : Ω) = Z.Qb f →
      χ f' = Q ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = Q) :
    ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
  refine ringHom_eq_of_isCentredPoint_of_eqOn_firstChart π₂ hπ₂ ((χ : A →+* Ω).comp (centerRingHom hA)) (fun r hr => ?_)
  show χ (centerRingHom hA r) = _
  rw [hχQ ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ (centerRingHom hA r) hr (by rw [← secondChartRingHom_eq_extendedPoint Z r]; rfl), ← hπ₂P,
    AlgHom.comp_apply]
  congr 1

theorem apply_letterVarValue_eq_mul_shiftedParameter (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (χ : A →ₐ[k] Ω) (huA : Y.u ∈ A) (U : Ω) (hU : U ≠ 0)
    (hχu : χ ⟨Y.u, huA⟩ = U) (hχc : ∀ i, χ ⟨Y.c i, hA.c i⟩ = shiftedParameter Z j c i * U)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (h1 : ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩) (i : Fin X.e) :
    χ (letterVarValue hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X X.ν₂.2⟩ * shiftedParameter Z j c i := by
  have hu0 := gaussVariable_ne_zero Y
  have e : letterVarValue hA i * ⟨Y.u, huA⟩ = centerRingHom hA X.ν₂ * ⟨Y.c i, hA.c i⟩ := by
    apply Subtype.ext
    show secondChartRingHom Y X.ν₂ / Y.u * Y.c i * Y.u = secondChartRingHom Y X.ν₂ * Y.c i
    field_simp
  have e2 := congrArg χ e
  rw [map_mul, map_mul, hχu, hχc, h1 X.ν₂] at e2
  apply mul_right_cancel₀ hU
  rw [e2]; ring

theorem eq_on_firstChart_of_eq_on_affineModel (Z : GaussExtension Y) (Q : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (π' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω)
    (hgen : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.A₁ → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → Q f₀ = π' f₁) :
    ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → Q f₀ = π' f₁ := by
  intro f f₀ f₁ hf h0 h1
  have hfc : (f : Ω) ∈ centerLocalization (normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
  obtain ⟨g, hg, h, hh, wh, hfe⟩ := hfc
  have hh0 : h ≠ 0 := by rintro rfl; simp at wh
  have hgK : g ∈ K := Z.hA₁.1.le_toSubalgebra hg
  have hhK : h ∈ K := Z.hA₁.1.le_toSubalgebra hh
  let gF : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨g, le_adjoinTuple_gaussVariable_gaussVars Z hgK⟩
  let hF : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨h, le_adjoinTuple_gaussVariable_gaussVars Z hhK⟩
  have hgC : g ∈ X.C₁.R := mem_firstChart_centerRing_of_mem_affineModel Z hg
  have hhC : h ∈ X.C₁.R := mem_firstChart_centerRing_of_mem_affineModel Z hh
  have hgR : Z.Qb gF ∈ Z.R₁.R := extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X (centerRing_firstChart_le_secondChart X hgC))
  have hhR : Z.Qb hF ∈ Z.R₁.R := extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X (centerRing_firstChart_le_secondChart X hhC))
  let g₀ : centerSubalgebraSupAdjoin X.C₁ a := ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hgC⟩
  let h₀ : centerSubalgebraSupAdjoin X.C₁ a := ⟨h, centerRing_firstChart_le_centerSubalgebraAdjoin X hhC⟩
  let g₁ : centerSubalgebraSupAdjoin Z.R₁ a := ⟨Z.Qb gF, centerRing_chart_le_centerSubalgebraAdjoin Z hgR⟩
  let h₁ : centerSubalgebraSupAdjoin Z.R₁ a := ⟨Z.Qb hF, centerRing_chart_le_centerSubalgebraAdjoin Z hhR⟩
  have eg : Q g₀ = π' g₁ := hgen gF g₀ g₁ hg rfl rfl
  have eh : Q h₀ = π' h₁ := hgen hF h₀ h₁ hh rfl rfl
  have hfh : f * hF = gF := Subtype.ext (by
    show (f : Ω) * h = g
    rw [hfe, div_mul_cancel₀ _ hh0])
  have r0 : f₀ * h₀ = g₀ := Subtype.ext (by
    show (f₀ : Ω) * h = g
    rw [← h0, hfe, div_mul_cancel₀ _ hh0])
  have r1 : f₁ * h₁ = g₁ := Subtype.ext (by
    show (f₁ : Ω) * Z.Qb hF = Z.Qb gF
    rw [h1, ← map_mul, hfh])
  have hiC : h⁻¹ ∈ X.C₁.R := by
    have : h⁻¹ ∈ centerLocalization (normValuation Ω) Z.A₁ := ⟨1, one_mem _, h, hh, wh, by rw [one_div]⟩
    rw [← Z.hA₁.2] at this; exact this
  have hu : h₀ * ⟨h⁻¹, centerRing_firstChart_le_centerSubalgebraAdjoin X hiC⟩ = 1 := Subtype.ext (by
    show h * h⁻¹ = 1
    exact mul_inv_cancel₀ hh0)
  have hQh : Q h₀ ≠ 0 := by
    intro e
    have := congrArg Q hu
    rw [map_mul, e, zero_mul, map_one] at this
    exact zero_ne_one this
  have q0 := congrArg Q r0
  have q1 := congrArg π' r1
  rw [map_mul] at q0 q1
  apply mul_right_cancel₀ hQh
  rw [q0, eg, ← q1, eh]

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end CenterRingHomAgreement

section CenterSubalgebraNearExtension

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem eq_on_adjoin_of_eq_on_set {Hs : Set Ω} {R : Subalgebra k Ω} (Γ₀ : Algebra.adjoin k Hs →ₐ[k] Ω) (π₁ : R →ₐ[k] Ω)
    {G : Set Ω} (hGH : Algebra.adjoin k G ≤ Algebra.adjoin k Hs) (hGR : Algebra.adjoin k G ≤ R)
    (h : ∀ t (ht : t ∈ G), Γ₀ ⟨t, hGH (Algebra.subset_adjoin ht)⟩ = π₁ ⟨t, hGR (Algebra.subset_adjoin ht)⟩) :
    ∀ t (ht : t ∈ Algebra.adjoin k G), Γ₀ ⟨t, hGH ht⟩ = π₁ ⟨t, hGR ht⟩ := by
  intro t ht
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c =>
    have e1 : (⟨algebraMap k Ω c, hGH (Subalgebra.algebraMap_mem _ c)⟩ : Algebra.adjoin k Hs) =
        algebraMap k (Algebra.adjoin k Hs) c := rfl
    have e2 : (⟨algebraMap k Ω c, hGR (Subalgebra.algebraMap_mem _ c)⟩ : R) = algebraMap k R c := rfl
    rw [e1, e2, AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy ihx ihy =>
    have e1 : (⟨x + y, hGH (add_mem hx hy)⟩ : Algebra.adjoin k Hs) = ⟨x, hGH hx⟩ + ⟨y, hGH hy⟩ := rfl
    have e2 : (⟨x + y, hGR (add_mem hx hy)⟩ : R) = ⟨x, hGR hx⟩ + ⟨y, hGR hy⟩ := rfl
    rw [e1, e2, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e1 : (⟨x * y, hGH (mul_mem hx hy)⟩ : Algebra.adjoin k Hs) = ⟨x, hGH hx⟩ * ⟨y, hGH hy⟩ := rfl
    have e2 : (⟨x * y, hGR (mul_mem hx hy)⟩ : R) = ⟨x, hGR hx⟩ * ⟨y, hGR hy⟩ := rfl
    rw [e1, e2, map_mul, map_mul, ihx, ihy]

theorem exists_near_eq_on_centerSubalgebra_of_near {B₀ T R : Subalgebra k Ω} (hR : R = centerSubalgebra (normValuation Ω) B₀) (hB₀T : B₀ ≤ T) (Γ Γ₀ : T →ₐ[k] Ω)
    (π₁ : R →ₐ[k] Ω) (hπ₁ : ∀ f, ‖π₁ f‖ ≤ 1)
    (h0 : ∀ t (h1 : t ∈ T) (h2 : t ∈ R), t ∈ B₀ → Γ₀ ⟨t, h1⟩ = π₁ ⟨t, h2⟩) (hcl : ∀ h, ‖Γ h - Γ₀ h‖ < 1) :
    ∃ π₁' : R →ₐ[k] Ω, (∀ f, ‖π₁' f - π₁ f‖ < 1) ∧ ∀ t (ht : t ∈ R) (htH : t ∈ T), π₁' ⟨t, ht⟩ = Γ ⟨t, htH⟩ := by
  subst hR
  let φ : B₀ →ₐ[k] Ω := Γ.comp (Subalgebra.inclusion hB₀T)
  have hφv : ∀ f : B₀, φ f = Γ ⟨f, hB₀T f.2⟩ := fun _ => rfl
  have hφ : ∀ f : B₀, ‖φ f - π₁ (Subalgebra.inclusion (le_centerSubalgebra (w := normValuation Ω) B₀) f)‖ < 1 := by
    intro f
    have e1 : Subalgebra.inclusion (le_centerSubalgebra (w := normValuation Ω) B₀) f = ⟨(f : Ω), le_centerSubalgebra (w := normValuation Ω) B₀ f.2⟩ :=
      Subtype.ext rfl
    rw [e1, hφv, ← h0 (f : Ω) (hB₀T f.2) _ f.2]
    exact hcl _
  obtain ⟨φ', hφ'e, hφ'n⟩ := PulledPointFunction.exists_extend_centerSubalgebra_near π₁ hπ₁ φ hφ
  refine ⟨φ', hφ'n, fun t htc htH => ?_⟩
  obtain ⟨g, h, hh, hq⟩ := PulledPointFunction.exists_eq_div_of_mem_centerSubalgebra htc
  have hn : ‖φ h‖ = 1 := PulledPointFunction.norm_apply_eq_one_of_norm_sub_lt_one π₁ hπ₁ φ hφ hh
  have hΓh : φ h ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one hn
  have h0' : (h : Ω) ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one hh
  have ethg : t * (h : Ω) = g := by rw [hq]; field_simp
  have e1 : φ' ⟨t, htc⟩ * φ h = φ g := by
    rw [← hφ'e, ← hφ'e, ← map_mul]
    congr 1
    apply Subtype.ext
    show t * (h : Ω) = g
    exact ethg
  have e2 : Γ ⟨t, htH⟩ * φ h = φ g := by
    rw [hφv, hφv, ← map_mul]
    congr 1
    apply Subtype.ext
    show t * (h : Ω) = g
    exact ethg
  exact mul_right_cancel₀ hΓh (e1.trans e2.symm)

theorem centerSubalgebraAdjoin_chart_eq_centerSubalgebra (Z : GaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)))) :
    centerSubalgebraSupAdjoin Z.R₁ a = centerSubalgebra (normValuation Ω) (Algebra.adjoin k (((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) ∪ Set.range a)) := by
  have hR : Z.R₁.R = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) :=
    SetLike.coe_injective (by rw [hH₀]; rfl)
  show centerSubalgebra (normValuation Ω) (Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) = _
  rw [hR, centerSubalgebra_sup_centerSubalgebra, Algebra.adjoin_union]

theorem exists_near_eq_on_centerSubalgebraAdjoin_chart (Z : GaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))))
    {Hs : Set Ω} (hHsH : ∀ h ∈ Desingularization.LogResolution.PushedBall.groundUnion κg H₀, Z.Qb h ∈ Algebra.adjoin k Hs) (hHsa : ∀ i, a i ∈ Algebra.adjoin k Hs)
    (Γ Γ₀ : Algebra.adjoin k Hs →ₐ[k] Ω) (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁)
    (h0H : ∀ h ∈ Desingularization.LogResolution.PushedBall.groundUnion κg H₀, ∀ (ht : Z.Qb h ∈ centerSubalgebraSupAdjoin Z.R₁ a) (htH : Z.Qb h ∈ Algebra.adjoin k Hs),
      Γ₀ ⟨Z.Qb h, htH⟩ = π₁ ⟨Z.Qb h, ht⟩)
    (h0a : ∀ i (ht : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a) (htH : a i ∈ Algebra.adjoin k Hs), Γ₀ ⟨a i, htH⟩ = π₁ ⟨a i, ht⟩)
    (hcl : ∀ h, ‖Γ h - Γ₀ h‖ < 1) :
    ∃ π₁' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, (∀ f, ‖π₁' f - π₁ f‖ < 1) ∧
      ∀ t (ht : t ∈ centerSubalgebraSupAdjoin Z.R₁ a) (htH : t ∈ Algebra.adjoin k Hs), π₁' ⟨t, ht⟩ = Γ ⟨t, htH⟩ := by
  have hctr := centerSubalgebraAdjoin_chart_eq_centerSubalgebra Z H₀ hH₀
  have hGH : Algebra.adjoin k (((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) ∪ Set.range a) ≤ Algebra.adjoin k Hs := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨h, hh, rfl⟩ | ⟨i, rfl⟩)
    · exact hHsH h hh
    · exact hHsa i
  have hGR : Algebra.adjoin k (((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) ∪ Set.range a) ≤ centerSubalgebraSupAdjoin Z.R₁ a :=
    (le_centerSubalgebra (w := normValuation Ω) _).trans hctr.ge
  have h0 := eq_on_adjoin_of_eq_on_set Γ₀ π₁ hGH hGR (by
    rintro t (⟨h, hh, rfl⟩ | ⟨i, rfl⟩)
    · exact h0H h hh _ _
    · exact h0a i _ _)
  exact exists_near_eq_on_centerSubalgebra_of_near hctr hGH Γ Γ₀ π₁ (fun f => (hπ₁.1 f).1) (fun t h1 h2 ht => h0 t ht) hcl

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end CenterSubalgebraNearExtension

section LiftedPointSameBall

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

variable {A : Subalgebra k Ω}

theorem letterMove_apply_eq_of_coe_eq (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (Q : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂) (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = Q)
    (i : Fin N) (f : centerSubalgebraSupAdjoin X.C₁ a) (hf : (f : Ω) = a i) : X.mΘ true (shiftedParameter Z j c) Q f = Q f :=
  (X.moves_apply_eq_of_mem_pointLevel_one _ (IdentityBallPoint.mem_pointLevel_one_of_isRestrictionSecondChart ⟨centerSubalgebraAdjoin_firstChart_le_secondChart, π₂, hπ₂, hπ₂P⟩) i f hf).1 true _ (nnnorm_shiftedParameter_le_radius hB Z hj c)

theorem isAdmissible_of_norm_sub_lt_one (χ ψ : A →ₐ[k] Ω) (hψ : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ : A →+* Ω)) (h : ∀ f, ‖χ f - ψ f‖ < 1) :
    Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (χ : A →+* Ω) := by
  refine LocalizationAtNormOne.isAdmissible_normLtOneIdeal_of_norm_le_one A χ (fun f => ?_) (fun f hf => ?_)
  · exact SecondChartExtension.norm_le_one_of_norm_sub_lt_one (hψ.1 f) (h f)
  · have h1 : ‖ψ f‖ < 1 := hψ.2 f (Ideal.subset_span hf)
    have e : χ f = (χ f - ψ f) + ψ f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h f) h1)

theorem exists_liesOver_sameBall_of_isLiftedPoint [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hGH : ExistsRingHomOfPresentedFunctions k Ω)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, allGaussVars Z i ∈ S)
    (hA1 : ∀ f ∈ A, ‖f‖ ≤ 1) (hIC : HasIdentityPrinciple Y.pushedGround A) (hA : ContainsChartGenerators Y A) (hvA : ∀ i, allGaussVars Z i ∈ A)
    (hdA : ∀ i, Fin.append a Y.c i ∈ A) (ψ : A →ₐ[k] Ω) (hAdm : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ : A →+* Ω))
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1)
    (hP₀a : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₀.1 f = a i)
    (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (thetaMap Z true (shiftedParameter Z j c) P₀))
    (π : S →ₐ[k] Ω) (P : Point Z) (hP : IsLiftedPoint Z ϑ S π P) (π₂' : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω)
    (hπ₂' : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂') (hπ₂'P : π₂'.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P.1)
    (χ : A →ₐ[k] Ω) (hχψu : ∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖χ f - ψ f‖ ≤ θu)
    (hχQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A) (z : S), (f' : Ω) = Z.Qb f → (z : Ω) = ϑ f → χ f' = π z)
    (hχa : ∀ i (f' : A), (f' : Ω) = a i → χ f' = P.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩)
    (hχc : ∀ i (f' : A), (f' : Ω) = Y.c i → χ f' = shiftedParameter Z j c i * P.2 0) (hPu : ‖P.2 0 - Y.u‖ < ‖Y.u‖)
    (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))))
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁) (hκG : (κg : Set Ω) ⊆ G₁) (hT : T ⊆ Z.R₁.R)
    (hTrep : ∀ t ∈ T, ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t)
    (hTH : ∀ h ∈ H₀, Z.Qb h ∈ T) (hTx : ∀ j, Z.R₁.x j ∈ T)
    (hxj : ∀ j, ∃ (hx : Z.R₁.x j ∈ A) (w : Ω) (W : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      g (Z.R₁.x j) = Z.R₁.x j * w ∧ IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) W ⟨z₀, hz₀⟩ ∧ W (A.val : A →+* Ω) = w ∧ ‖w - z₀‖ < 1 ∧
      ‖w‖ = 1 ∧ z₀⁻¹ ∈ A ∧ ‖χ ⟨_, hx⟩ - ψ ⟨_, hx⟩‖ < ‖ψ ⟨_, hx⟩‖) :
    ∃ π₁' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, LiesOver Z π₁' (thetaMap Z true (shiftedParameter Z j c) P) ∧ IsInUnitBallOf Z.R₁.x π₁ π₁' := by
  classical
  have hχψ : ∀ f, ‖χ f - ψ f‖ < 1 := fun f => let ⟨_, h1, h2⟩ := hχψu; (h2 f).trans_lt h1
  have hκH : (Y.pushedGround : Set Ω) ⊆ generatorSet Z G₁ T := fun y hy => by
    obtain ⟨f, hf, e⟩ := (UniformNearness.mem_groundField_iff_exists_extendedPoint Z).1 hy
    exact Or.inl (Or.inl (Or.inl ⟨f, hκG hf, e⟩))
  have hrep := exists_isPresentedFunction_of_mem_generatorSet Z hg hA hvA hdA hG₁ hTrep
  have hAdmχ := isAdmissible_of_norm_sub_lt_one χ ψ hAdm hχψ
  obtain ⟨Γ₀, hl₀, hΓ₀⟩ := hGH Y.pushedGround A hA1 hIC g (generatorSet Z G₁ T) (UniformNearness.isUniformlyNearId_of_isCompatibleAutomorphism hg) hκH hrep ψ hAdm
  obtain ⟨Γ, hl, hΓ⟩ := hGH Y.pushedGround A hA1 hIC g (generatorSet Z G₁ T) (UniformNearness.isUniformlyNearId_of_isCompatibleAutomorphism hg) hκH hrep χ hAdmχ
  have hΓ₀u : ∀ (h : Algebra.adjoin k (generatorSet Z G₁ T)) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h →
      F (ψ : A →+* Ω) = Γ₀ h := fun h F hF e => (hΓ₀ h).2 F hF e
  have hΓu : ∀ (h : Algebra.adjoin k (generatorSet Z G₁ T)) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h →
      F (χ : A →+* Ω) = Γ h := fun h F hF e => (hΓ h).2 F hF e
  have hR : ∀ t (ht : t ∈ Z.R₁.R) (htH : t ∈ Algebra.adjoin k (generatorSet Z G₁ T)),
      Γ₀ ⟨t, htH⟩ = π₁ ⟨t, centerRing_chart_le_centerSubalgebraAdjoin Z ht⟩ := fun t ht htH =>
    algHom_eq_of_mem_chart_centerRing_of_isLiftedPoint hB Z hj hg c ϑ hTh S hϑS hvS hA hvA ψ hψQb hψd P₀ hP₀ π₂ hπ₂ hπ₂P π₁ hπ₁ ho₁ Γ₀ hΓ₀u
      (extendedPoint_mem_adjoin_generatorSet Z hG₁) (variables_mem_adjoin_generatorSet Z G₁ T) ht htH
  have haA : ∀ i, a i ∈ A := fun i => by
    have := hdA (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have haH : ∀ i, a i ∈ Algebra.adjoin k (generatorSet Z G₁ T) := fun i => by
    have := append_familyParams_mem_adjoin_generatorSet Z G₁ T (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have hψa : ∀ i, ψ ⟨a i, haA i⟩ = a i := fun i => by
    rw [hψd (Fin.castAdd X.e i) _ (by rw [Fin.append_left])]
    simp [arrowParameterValues]
  have hΓa : ∀ i, Γ ⟨a i, haH i⟩ = χ ⟨a i, haA i⟩ ∧ Γ₀ ⟨a i, haH i⟩ = ψ ⟨a i, haA i⟩ := by
    intro i
    have hF : PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) (fun χ' : A →+* Ω => χ' ⟨a i, haA i⟩) := ⟨_, IsPresentedFunction.const _⟩
    have hv : (fun χ' : A →+* Ω => χ' ⟨a i, haA i⟩) (A.val : A →+* Ω) = g (a i) := (apply_tuple_eq_of_isCompatibleAutomorphism hg i).symm
    exact ⟨(hΓu ⟨a i, haH i⟩ _ hF hv).symm, (hΓ₀u ⟨a i, haH i⟩ _ hF hv).symm⟩
  have hvval : ∀ i, Γ ⟨_, variables_mem_adjoin_generatorSet Z G₁ T i⟩ = χ ⟨_, hvA i⟩ := fun i =>
    (hΓu ⟨_, variables_mem_adjoin_generatorSet Z G₁ T i⟩ (fun χ' : A →+* Ω => χ' ⟨_, hvA i⟩) ⟨_, IsPresentedFunction.const _⟩ (apply_variables_of_isCompatibleAutomorphism Z hg i).symm).symm
  have hπ₁a : ∀ i (ht : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a), π₁ ⟨a i, ht⟩ = a i := by
    intro i ht
    have e := ho₁.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, ht⟩ rfl rfl
    rw [← e]
    show X.mΘ true (shiftedParameter Z j c) P₀.1 ⟨a i, _⟩ = a i
    rw [letterMove_apply_eq_of_coe_eq hB Z hj c P₀.1 π₂ hπ₂ hπ₂P i _ rfl]
    exact hP₀a i _ rfl
  have hHsH : ∀ h ∈ Desingularization.LogResolution.PushedBall.groundUnion κg H₀, Z.Qb h ∈ Algebra.adjoin k (generatorSet Z G₁ T) := by
    rintro h (hh | hh)
    · exact Algebra.subset_adjoin (hκH ((UniformNearness.mem_groundField_iff_exists_extendedPoint Z).2 ⟨h, hh, rfl⟩))
    · exact mem_adjoin_generatorSet_of_mem Z G₁ T (hTH h hh)
  have hHR : ∀ h ∈ Desingularization.LogResolution.PushedBall.groundUnion κg H₀, Z.Qb h ∈ Z.R₁.R := fun h hh => by
    rw [← SetLike.mem_coe, hH₀]; exact le_centerSubalgebra (w := normValuation Ω) _ (Algebra.subset_adjoin ⟨h, hh, rfl⟩)
  obtain ⟨π₁', hnear, hval⟩ := exists_near_eq_on_centerSubalgebraAdjoin_chart Z H₀ hH₀ hHsH haH Γ Γ₀ π₁ hπ₁
    (fun h hh ht htH => by rw [hR _ (hHR h hh) htH])
    (fun i ht htH => by rw [(hΓa i).2, hψa, hπ₁a i ht])
    (fun h => (LocalizationAtNormOne.norm_sub_lt_one_and_norm_le_one_of_near A χ ψ hAdmχ hAdm hχψ _ g Γ Γ₀ hΓ hΓ₀ h).1)
  have hP1R : ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂' ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ :=
    apply_centerRingHom_eq_of_comp_inclusion_eq Z hA χ P.1 (fun f f' hf e => (hχQb f f' ⟨ϑ f, hϑS f hf⟩ e rfl).trans
      (hP.1 f ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ ⟨ϑ f, hϑS f hf⟩ hf rfl rfl).symm) π₂' hπ₂' hπ₂'P
  have huA : Y.u ∈ A := by have := hvA 0; rwa [variables_zero] at this
  have hχu : χ ⟨Y.u, huA⟩ = P.2 0 := by
    rw [hχQb ⟨allGaussVars Z 0, variables_mem_adjoinTuple Z 0⟩ ⟨Y.u, huA⟩ ⟨allGaussVars Z 0, hvS 0⟩ (by rw [extendedPoint_variables, variables_zero]) (hTh.2 0 _ rfl).symm]
    exact (hP.2.2 0 _ rfl).symm
  have hPu0 : P.2 0 ≠ 0 := by
    intro h0
    have := SecondChartExtension.norm_eq_of_norm_sub_lt hPu
    rw [h0, norm_zero] at this
    exact gaussVariable_ne_zero Y (norm_eq_zero.1 this.symm)
  have h2 := apply_letterVarValue_eq_mul_shiftedParameter Z hA j c χ huA (P.2 0) hPu0 hχu (fun i => hχc i _ rfl) π₂' hP1R
  have hgen : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.A₁ → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → X.mΘ true (shiftedParameter Z j c) P.1 f₀ = π₁' f₁ := by
    intro f f₀ f₁ hf h0 h1
    have hm := extendedPoint_mem_adjoin_generatorSet Z (T := T) hG₁ f hf
    have hmR : Z.Qb f ∈ centerSubalgebraSupAdjoin Z.R₁ a := by rw [← h1]; exact f₁.2
    have ef : f₁ = ⟨Z.Qb f, hmR⟩ := Subtype.ext h1
    rw [ef, hval _ hmR hm, algHom_extendedPoint_eq_letterMove_of_mem_firstChart Z hA g hg.2.1 Γ (χ : A →+* Ω) hΓu π₂' hπ₂' (shiftedParameter Z j c) (nnnorm_shiftedParameter_le_radius hB Z hj c) hP1R h2 f
      (mem_firstChart_centerRing_of_mem_affineModel Z hf) hm, hπ₂'P]
    congr 1
    exact Subtype.ext h0.symm
  have ha' : ∀ i (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f₀ : Ω) = a i → (f₁ : Ω) = a i →
      X.mΘ true (shiftedParameter Z j c) P.1 f₀ = π₁' f₁ := by
    intro i f₀ f₁ h0 h1
    rw [letterMove_apply_eq_of_coe_eq hB Z hj c P.1 π₂' hπ₂' hπ₂'P i f₀ h0]
    have hmR : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a := by rw [← h1]; exact f₁.2
    have ef : f₁ = ⟨a i, hmR⟩ := Subtype.ext h1
    have ef0 : f₀ = ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ := Subtype.ext h0
    rw [ef, ef0, hval (a i) hmR (haH i), (hΓa i).1, hχa i _ rfl]
  have hvars : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = allGaussVars Z i → π₁' f = P.2 i := by
    intro i f hf
    have hmR : allGaussVars Z i ∈ centerSubalgebraSupAdjoin Z.R₁ a := by rw [← hf]; exact f.2
    have ef : f = ⟨allGaussVars Z i, hmR⟩ := Subtype.ext hf
    rw [ef, hval _ hmR (variables_mem_adjoin_generatorSet Z G₁ T i), hvval i,
      hχQb ⟨allGaussVars Z i, variables_mem_adjoinTuple Z i⟩ ⟨_, hvA i⟩ ⟨allGaussVars Z i, hvS i⟩ (extendedPoint_variables Z i).symm (hTh.2 i _ rfl).symm]
    exact (hP.2.2 i _ rfl).symm
  have hunif : ∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖π₁' f - π₁ f‖ ≤ θu := by
    obtain ⟨θ₁, h1, k1⟩ := hl
    obtain ⟨θ₂, h2', k2⟩ := hχψu
    obtain ⟨θ₃, h3, k3⟩ := hl₀
    obtain ⟨θ, h0, hθ, hb⟩ := UniformNearness.exists_lt_one_norm_sub_le_on_union_finite π₁ π₁' hnear (κ := (Y.pushedGround : Set Ω))
      ⟨max θ₁ (max θ₂ θ₃), max_lt h1 (max_lt h2' h3), fun f hf => by
        have hfH : (f : Ω) ∈ Algebra.adjoin k (generatorSet Z G₁ T) := Algebra.subset_adjoin (hκH hf)
        obtain ⟨y, hy, ey⟩ := (UniformNearness.mem_groundField_iff_exists_extendedPoint Z).1 hf
        have hfR : (f : Ω) ∈ Z.R₁.R := ey ▸ hHR y (Or.inl hy)
        have e1 : π₁' f = Γ ⟨f, hfH⟩ := hval _ f.2 hfH
        have e2 : π₁ f = Γ₀ ⟨f, hfH⟩ := (hR _ hfR hfH).symm
        let fA : A := ⟨f, hIC.1 _ hf⟩
        have e3 : π₁' f - π₁ f = (Γ ⟨f, hfH⟩ - χ fA) + ((χ fA - ψ fA) + -(Γ₀ ⟨f, hfH⟩ - ψ fA)) := by
          rw [e1, e2]; ring
        rw [e3]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (k1 _ fA hf rfl) ?_)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (k2 fA) ?_)
        rw [norm_neg]; exact k3 _ fA hf rfl⟩
      (F := ((fun f => Z.Qb f) '' (H₀ : Set _)) ∪ Set.range a) ((H₀.finite_toSet.image _).union (Set.finite_range a))
    refine ⟨θ, hθ, UniformNearness.norm_sub_le_on_centerSubalgebra (centerSubalgebraAdjoin_chart_eq_centerSubalgebra Z H₀ hH₀) π₁ π₁' (fun f => (hπ₁.1 f).1)
      (fun f => SecondChartExtension.norm_le_one_of_norm_sub_lt_one (hπ₁.1 f).1 (hnear f)) h0 fun f hf => hb f ?_⟩
    rcases hf with ⟨h, hh | hh, e⟩ | hf
    · exact Or.inl ((UniformNearness.mem_groundField_iff_exists_extendedPoint Z).2 ⟨h, hh, e⟩)
    · exact Or.inr (Or.inl ⟨h, hh, e⟩)
    · exact Or.inr (Or.inr hf)
  refine ⟨π₁', ⟨⟨eq_on_firstChart_of_eq_on_affineModel Z _ π₁' hgen, ha'⟩, hvars⟩, hunif, fun j f hf => ?_⟩
  obtain ⟨hx, w, W, z₀, hz₀, hw, hW, hWv, hwz, hw1, hzi, hrel⟩ := hxj j
  have hxH : Z.R₁.x j ∈ Algebra.adjoin k (generatorSet Z G₁ T) := mem_adjoin_generatorSet_of_mem Z G₁ T (hTx j)
  have hxR : Z.R₁.x j ∈ Z.R₁.R := hT (hTx j)
  have ef : f = ⟨Z.R₁.x j, centerRing_chart_le_centerSubalgebraAdjoin Z hxR⟩ := Subtype.ext hf
  obtain ⟨-, -, hlt⟩ := LocalizationAtNormOne.isPresentedValueAt_eq_mul_and_norm_sub_lt A χ ψ hAdmχ hAdm hχψ _ g Γ Γ₀ hΓ hΓ₀ ⟨_, hxH⟩ hx w hw W z₀ hz₀ hW
    hWv hwz hw1 hzi hrel
  rw [ef, hval _ _ hxH, ← hR _ hxR hxH]
  exact hlt

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end LiftedPointSameBall

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem norm_shiftedParameter_mul_sub_lt_one (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (hB : IsLargeHahnField k Ω) (c : Fin X.e → Polynomial k) {πu : Ω} (hu : ‖πu - Y.u‖ < ‖Y.u‖) (i : Fin X.e) :
    ‖shiftedParameter Z j c i * πu - (Y.s' i - constantsAtRatio Z j c i)‖ < 1 := by
  rw [shiftedParameter_eq]
  have hu0 := gaussVariable_ne_zero Y
  have e : (Y.s' i - constantsAtRatio Z j c i) / Y.u * πu - (Y.s' i - constantsAtRatio Z j c i) =
      (Y.s' i - constantsAtRatio Z j c i) * ((πu - Y.u) / Y.u) := by
    field_simp
  have hc : ‖constantsAtRatio Z j c i‖ ≤ 1 := norm_constantsAtRatio_le_one (fun c hc => hB.triv c hc) Z hj c i
  have h1 : ‖Y.s' i - constantsAtRatio Z j c i‖ ≤ 1 := by
    have h3 := IsUltrametricDist.norm_add_le_max (Y.s' i) (-(constantsAtRatio Z j c i))
    rw [← sub_eq_add_neg, norm_neg] at h3
    exact h3.trans (max_le (norm_scaledParams_eq_one Y i).le hc)
  have h2 : ‖(πu - Y.u) / Y.u‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hu0)).2 hu
  rw [e, norm_mul]
  calc ‖Y.s' i - constantsAtRatio Z j c i‖ * ‖(πu - Y.u) / Y.u‖ ≤ 1 * ‖(πu - Y.u) / Y.u‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact h2

theorem isCentredPoint_secondChart_val (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (centerSubalgebraSupAdjoin X.C₂ a).val := by
  refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun i f hf => ?_⟩
  · exact SecondChartExtension.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK f
  · rw [Subalgebra.coe_val]; exact h
  · rw [Subalgebra.coe_val, hf]

theorem val_comp_inclusion_centerSubalgebraAdjoin : (centerSubalgebraSupAdjoin X.C₂ a).val.comp (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X)) = (centerSubalgebraSupAdjoin X.C₁ a).val := by
  ext f
  rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem isRestrictionSecondChart_firstChart_val (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : SecondChartExtension.IsRestrictionSecondChart X (centerSubalgebraSupAdjoin X.C₁ a).val :=
  ⟨SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X, (centerSubalgebraSupAdjoin X.C₂ a).val, isCentredPoint_secondChart_val hGK, val_comp_inclusion_centerSubalgebraAdjoin⟩

theorem extendedPoint_mem_chart_centerRing_of_mem (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)}
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))))
    {h : adjoinTuple (adjoinTuple K ![Y.u]) Z.b} (hh : h ∈ H₀) : Z.Qb h ∈ Z.R₁.R := by
  rw [← SetLike.mem_coe, hH₀]
  exact ⟨Z.Qb h, Algebra.subset_adjoin ⟨h, Or.inr hh, rfl⟩, 1, one_mem _, by simp, by simp⟩

theorem shiftedDynamicsMapsInto_of_henselianCommutesWithPoint (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (hSp : MemHenselizationIsPresented k Ω) (hGH : ExistsRingHomOfPresentedFunctions k Ω)
    (hEnv : IdentityPrinciple.ExistsAdmissibleLocalSubalgebra (X := X) (Y := Y)) (hGzA : HenselianCommutesWithPoint (X := X) (Y := Y)) : ShiftedDynamicsMapsInto (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hC
  have hC' := hC
  obtain ⟨-, hΘ, -, -, -, -, -, hb1, -, -, hB, hCS, hAC, hAK, -, ⟨g, hg⟩, -, hGQd, hH₀⟩ := hC'
  haveI := hCS; haveI := hAC; haveI := hAK
  have hRd1 : ∀ f ∈ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c), ‖f‖ ≤ 1 := fun f hf =>
    SecondChartExtension.norm_le_one_of_mem_centerSubalgebraAdjoin Z.R₁ hGQd ⟨f, hf⟩
  let T : Finset Ω := H₀.image (fun f => Z.Qb f) ∪ Finset.univ.image Z.R₁.x
  have hTR : ∀ t ∈ T, t ∈ Z.R₁.R := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      exact extendedPoint_mem_chart_centerRing_of_mem Z hH₀ hf
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact (Z.R₁.x_mem j).1
  let W : Finset Ω := T.image g ∪ Finset.univ.image (fun j => g (Z.R₁.x j) / Z.R₁.x j)
  have hWl : ∀ z ∈ W, z ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)) := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact (hg.2.2.2.1 t (hTR t ht)).1
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact hg.2.2.2.2 j
  have hsp : ∀ z : Ω, ∃ (U : Finset Ω) (z₀ : Ω), z ∈ W → (z₀ ∈ U ∧
      (↑U : Set Ω) ⊆ centerLocalization (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)) ∧ ‖z - z₀‖ < 1 ∧
      ∀ (A : Subalgebra k Ω) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), (∀ c ∈ Y.pushedGround, c ∈ A) → PushedBall.IsFFiniteSubfield Y.pushedGround →
        (∀ f ∈ A, ‖f‖ ≤ 1) → (∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A) →
        ∃ F : (A →+* Ω) → Ω, IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F (A.val : A →+* Ω) = z) := by
    intro z
    by_cases hz : z ∈ W
    · obtain ⟨U, z₀, h1, h2, h3, h4⟩ := hSp Y.pushedGround _ hRd1 z (hWl z hz)
      exact ⟨U, z₀, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hz⟩
  choose Uf zf hUf using hsp
  obtain ⟨A₂, hA₂aff, hA₂⟩ := X.secondChart_isCenterOfFiniteType
  obtain ⟨G₂, hG₂⟩ := hA₂aff.1.2.2
  obtain ⟨S₁, hS₁⟩ := Z.hA₁.1.1.2.2
  have hG₁ : Algebra.adjoin k ((κg : Set Ω) ∪ ↑S₁) = Z.A₁ := hS₁.symm
  let U : Finset Ω := W.biUnion Uf ∪ Finset.univ.image (allGaussVars Z) ∪ G₂.image (extendedPointFun Z) ∪ {secondChartRingHom Y X.ν₂ / Y.u} ∪
    Finset.univ.image Z.R₁.x
  have hG₂C : ∀ x ∈ G₂, x ∈ X.C₂.R := by
    intro x hx
    show x ∈ (X.C₂.R : Set Ω); rw [hA₂]
    exact ⟨x, hG₂ ▸ Algebra.subset_adjoin (Or.inr hx), 1, one_mem _, by simp, by simp⟩
  have hU : (↑U : Set Ω) ⊆ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) := by
    intro x hx
    simp only [U, Finset.coe_union, Finset.coe_biUnion, Finset.coe_image, Finset.coe_singleton,
      Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, Finset.mem_coe] at hx
    rcases hx with ((((⟨t, ht, hx⟩ | ⟨i, -, rfl⟩) | ⟨y, hy, rfl⟩) | rfl) | ⟨j, -, rfl⟩)
    · exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.centerLocalization_centerSubalgebra_subset _ ((hUf t ht).2.1 hx)
    · exact centerSubalgebraAdjoin_le_append Z (variables_mem_centerSubalgebraAdjoin Z i)
    · rw [extendedPointFun_eq Z (mem_adjoinTuple_of_mem_secondChart Z _ (hG₂C y hy))]
      exact chart_centerRing_le_centerSubalgebraAdjoin Z (extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X (hG₂C y hy)))
    · exact chart_centerRing_le_centerSubalgebraAdjoin Z (secondChartRingHom_secondScale_div_mem_chart Z)
    · exact chart_centerRing_le_centerSubalgebraAdjoin Z (Z.R₁.x_mem j).1
  obtain ⟨H1, hH1⟩ := hEnv Z j hj D H₀ hC U hU
  obtain ⟨H2, hH2⟩ := hGzA Z j hj D H₀ hC
  obtain ⟨H3, hH3⟩ := genericSpecialization_norm_sub_gaussVariable_lt Z j D H₀ hC
  obtain ⟨H4, hH4⟩ := genericSpecialization_norm_monomialCoords Z j D H₀ hC
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4, fun c ϑ C' S hG hn => ?_⟩
  obtain ⟨A, ψ, hAle, hIC, hUA, hdA, -, hψU, hinv, hAdm, hψQb', hψd, hχex⟩ :=
    hH1 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  have A2 := hH2 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  have U3 := hH3 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  have X4 := hH4 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  intro hϑS π hπ P P₀ hP hP₀ hR2 hR2₀ hP₀a
  have hG' := hG
  obtain ⟨hTh, -, -, -, hvS', -, -, hS⟩ := hG'
  have hvS : ∀ i, allGaussVars Z i ∈ S := fun i => by rw [← SetLike.mem_coe, hS]; exact hvS' i
  have hRS : ∀ f ∈ C'.R, f ∈ S := fun f hf => by rw [← SetLike.mem_coe, hS]; exact StableToricRefinement.mem_localHenselization_of_mem _ _ (mem_centerRing_of_isCenterOfFiniteType hG.2.1.2.2.2) f hf
  have hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f :=
    fun f f' h => (hψQb' f f' h).1
  have hid : IsLiftedPoint Z ϑ S S.val (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z)) :=
    A2 hϑS (identityPoint Z) S.val (IdentityBallPoint.isInUnitBall_val C' S) (fun f z h => by simpa [identityPoint] using h)
      (fun i f h => by simp [identityPoint, h]) (fun i z h => by simp [identityPoint, h]) (isRestrictionSecondChart_firstChart_val hGK)
  obtain ⟨π₁, hπ₁, ho₁⟩ := exists_isCentredPoint_liesOver_translate Z j hj D H₀ hC c ϑ S hϑS hvS hid P₀ hP₀ hR2₀ hP₀a
  rw [hΘ] at ho₁
  have hPu0 : P.2 0 = π ⟨allGaussVars Z 0, hvS 0⟩ := hP.2.2 0 _ rfl
  have hu : ‖P.2 0 - Y.u‖ < ‖Y.u‖ := by rw [hPu0]; exact U3 π hπ ⟨allGaussVars Z 0, hvS 0⟩ (variables_zero Z)
  let d' : Fin (N + X.e) → Ω := Fin.append (fun i => P.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩)
    (fun i => shiftedParameter Z j c i * P.2 0)
  have hd' : ∀ i, ‖d' i - arrowParameterValues Y (constantsAtRatio Z j c) i‖ < 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [d', arrowParameterValues, Fin.append_left]
      exact hP.2.1 i _ rfl
    · simp only [d', arrowParameterValues, Fin.append_right]
      exact norm_shiftedParameter_mul_sub_lt_one Z hj hB c hu i
  obtain ⟨χ, hχψ, hχQb, hχd⟩ := hχex π hπ d' hd'
  have hχa : ∀ i (f' : A), (f' : Ω) = a i → χ f' = P.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ := fun i f' hf' => by
    rw [hχd (Fin.castAdd X.e i) f' (by rw [Fin.append_left]; exact hf')]
    simp only [d', Fin.append_left]
  have hχc : ∀ i (f' : A), (f' : Ω) = Y.c i → χ f' = shiftedParameter Z j c i * P.2 0 := fun i f' hf' => by
    rw [hχd (Fin.natAdd N i) f' (by rw [Fin.append_right]; exact hf')]
    simp only [d', Fin.append_right]
  have hA1 : ∀ f ∈ A, ‖f‖ ≤ 1 := fun f hf => hRd1 f (hAle hf)
  have hUinv : ∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A := inv_mem_of_norm_eq_one_of_subset ψ (Finset.Subset.refl U) hUA hψU hinv
  have hvA : ∀ i, allGaussVars Z i ∈ A := fun i => hUA (by simp [U])
  have hxA : ∀ j, Z.R₁.x j ∈ A := fun j => hUA (by simp [U])
  have hnuA : secondChartRingHom Y X.ν₂ / Y.u ∈ A := hUA (by simp [U])
  have hR2₀' := hR2₀
  obtain ⟨h12₀, π₂₀, hπ₂₀, hπ₂₀P⟩ := hR2₀'
  have hR2' := hR2
  obtain ⟨h12', π₂', hπ₂', hπ₂'P⟩ := hR2'
  have hW : ∀ x ∈ A₂, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A := by
    refine exists_extendedPoint_mem_of_adjoin_eq Z hG₂.symm ?_
    rintro x (hx | hx)
    · exact ⟨⟨x, le_adjoinTuple_gaussVariable_gaussVars Z (X.mem_of_mem_ground x hx)⟩, rfl, hIC.1 _ ((UniformNearness.mem_groundField_iff_exists_extendedPoint Z).2 ⟨_, hx, rfl⟩)⟩
    exact ⟨⟨x, mem_adjoinTuple_of_mem_secondChart Z _ (hG₂C x hx)⟩, rfl,
      hUA (by
        rw [← extendedPointFun_eq Z (mem_adjoinTuple_of_mem_secondChart Z _ (hG₂C x hx))]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx)))))⟩
  have hAR : ContainsChartGenerators Y A := containsChartGenerators_of_isLiftedPoint Z ϑ S hϑS ψ hinv hψQb P₀ hP₀ π₂₀ hπ₂₀ hπ₂₀P hA₂ hW hnuA
    (fun i => by simpa using hdA (Fin.natAdd N i))
  have hWU : ∀ z (hz : z ∈ W), Uf z ⊆ U := fun z hz x hx => by
    simp only [U, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz, hx⟩)))
  have hrepA : ∀ z (hz : z ∈ W), ∃ (hz₀ : zf z ∈ A) (F : (A →+* Ω) → Ω),
      IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ⟨zf z, hz₀⟩ ∧ F (A.val : A →+* Ω) = z := by
    intro z hz
    have hz₀ : zf z ∈ A := hUA (hWU z hz (hUf z hz).1)
    obtain ⟨F, hF⟩ := (hUf z hz).2.2.2 A (fun x hx => hUA (hWU z hz hx)) hz₀ hIC.1 hIC.2.1 hA1
      (inv_mem_of_norm_eq_one_of_subset ψ (hWU z hz) hUA hψU hinv)
    exact ⟨hz₀, F, hF⟩
  have hTrep : ∀ t ∈ (T : Set Ω), ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t := by
    intro t ht
    obtain ⟨hz, F, hF, e⟩ := hrepA (g t) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
    exact ⟨F, ⟨_, hF⟩, e⟩
  have hxj : ∀ j, ∃ (hx : Z.R₁.x j ∈ A) (w : Ω) (W' : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      g (Z.R₁.x j) = Z.R₁.x j * w ∧ IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) W' ⟨z₀, hz₀⟩ ∧ W' (A.val : A →+* Ω) = w ∧ ‖w - z₀‖ < 1 ∧
      ‖w‖ = 1 ∧ z₀⁻¹ ∈ A ∧ ‖χ ⟨_, hx⟩ - ψ ⟨_, hx⟩‖ < ‖ψ ⟨_, hx⟩‖ := by
    intro j
    have hx0 : Z.R₁.x j ≠ 0 := Z.R₁.valIndep.1 j
    have hwW : g (Z.R₁.x j) / Z.R₁.x j ∈ W :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
    obtain ⟨hz₀, F, hF, hFv⟩ := hrepA _ hwW
    have hw1 : ‖g (Z.R₁.x j) / Z.R₁.x j‖ = 1 := by
      rw [norm_div, hg.1, div_self (norm_ne_zero_iff.2 hx0)]
    have hwz := (hUf _ hwW).2.2.1
    have hz1 : ‖zf (g (Z.R₁.x j) / Z.R₁.x j)‖ = 1 := by
      have := SecondChartExtension.norm_eq_of_norm_sub_lt (x := zf (g (Z.R₁.x j) / Z.R₁.x j)) (y := g (Z.R₁.x j) / Z.R₁.x j)
        (by rw [norm_sub_rev, hw1]; exact hwz)
      rwa [hw1] at this
    have hzi := hUinv _ (hWU _ hwW (hUf _ hwW).1) hz1
    obtain ⟨f, hf⟩ : ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = Z.R₁.x j :=
      AlgHom.mem_fieldRange.1 (MonomialElements.mem_of_mem_centerRing Z.R₁ (Z.R₁.x_mem j).1)
    obtain ⟨hψx, hϑC⟩ := hψQb' f ⟨_, hxA j⟩ hf.symm
    obtain ⟨-, -, hlt⟩ := X4 π hπ j f hf
    have hχx := hχQb f ⟨_, hxA j⟩ ⟨ϑ f, hRS _ hϑC⟩ hf.symm rfl
    refine ⟨hxA j, _, F, _, hz₀, by rw [mul_div_cancel₀ _ hx0], hF, hFv, hwz, hw1, hzi, ?_⟩
    rw [hχx, hψx]
    exact hlt _ rfl
  obtain ⟨π₁', ho', hsame⟩ := exists_liesOver_sameBall_of_isLiftedPoint hB hGH Z hj hg c ϑ hTh S hϑS hvS hA1 hIC hAR hvA hdA ψ hAdm hψQb hψd P₀ hP₀
    π₂₀ hπ₂₀ hπ₂₀P hP₀a π₁ hπ₁ ho₁ π P hP π₂' hπ₂' hπ₂'P χ hχψ hχQb hχa hχc hu H₀ hH₀ hG₁ Set.subset_union_left
    (fun t ht => hTR t ht) hTrep
    (fun h hh => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh))
    (fun j => Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
    hxj
  rw [hb1, hΘ]
  exact Or.inr ⟨π₁, π₁', hπ₁, ho₁, ho', hsame⟩

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
