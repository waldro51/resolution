module

public import Desingularization.LogResolution.StableChartRefinement.EqualizerSubalgebra
public import Desingularization.LogResolution.StableChartRefinement.ChartDynamics

@[expose] public section

section SameChartBall

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem sameChartBall_equivalence (Z : GaussExtension Y) : Equivalence (SameChartBall Z) := by
  refine ⟨fun P => Or.inl rfl, ?_, ?_⟩
  · rintro P P' (rfl | ⟨π, π', hπ, ho, ho', hs⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨π', π, isCentredPoint_of_isInUnitBallOf hπ hs, ho', ho, isInUnitBallOf_symm hs⟩
  · rintro P P' P'' (rfl | ⟨π, π', hπ, ho, ho', hs⟩) h2
    · exact h2
    · rcases h2 with rfl | ⟨σ, σ', hσ, hoσ, hoσ', hs'⟩
      · exact Or.inr ⟨π, π', hπ, ho, ho', hs⟩
      · have e : π' = σ := eq_of_liesOver Z π' σ (isCentredPoint_of_isInUnitBallOf hπ hs).2 P' ho' hoσ
        subst e
        exact Or.inr ⟨π, σ', hπ, ho, hoσ', isInUnitBallOf_trans hs hs'⟩

theorem variables_eq_gaussVariable_or_gaussVars (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : allGaussVars Z i = Y.u ∨ ∃ j, allGaussVars Z i = Z.b j := by
  refine Fin.cases (Or.inl (variables_zero Z)) (fun j => Or.inr ⟨j, variables_succ Z j⟩) i

theorem exists_isCentredPoint_liesOver_of_isConjugateOverChartPoint (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (Q : Point Z) (hQ : IsConjugateOverChartPoint Z Q) :
    ∃ π, IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π ∧ LiesOver Z π Q := by
  obtain ⟨j, hj, -, ho⟩ := hQ
  exact ⟨_, isCentredPoint_comp_of_isometry hB Y Z.R₁ j hj, ho⟩

theorem sameChartBall_of_isClose (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (hZ : Z.LiftsCloseMoves) (Q Q' Q'' : Point Z) (hQ : IsConjugateOverChartPoint Z Q)
    (h1 : SameChartBall Z Q Q') (h2 : IsClose Z Q' Q'') : SameChartBall Z Q Q'' := by
  obtain ⟨π₀, hπ₀, ho₀⟩ := exists_isCentredPoint_liesOver_of_isConjugateOverChartPoint hB Z Q hQ
  have key : ∃ π', IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π' ∧ LiesOver Z π' Q' ∧ (π' = π₀ ∨ IsInUnitBallOf Z.R₁.x π₀ π') := by
    rcases h1 with rfl | ⟨π, π', hπ, ho, ho', hs⟩
    · exact ⟨π₀, hπ₀, ho₀, Or.inl rfl⟩
    · have e : π₀ = π := eq_of_liesOver Z π₀ π hπ₀.2 Q ho₀ ho
      subst e
      exact ⟨π', isCentredPoint_of_isInUnitBallOf hπ hs, ho', Or.inr hs⟩
  obtain ⟨π', hπ', ho', hb⟩ := key
  obtain ⟨hc1, hc2⟩ := h2
  obtain ⟨π'', hs'', hU'', hfix⟩ := hZ π' Q'.1 Q''.1 hπ' ho'.1 hc1
  have ho'' : LiesOver Z π'' Q'' := by
    refine ⟨hU'', fun i f hf => ?_⟩
    have hf' : (f : Ω) = Y.u ∨ ∃ l, (f : Ω) = Z.b l := by
      rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩
      · exact Or.inl (hf.trans h)
      · exact Or.inr ⟨l, hf.trans h⟩
    rw [hfix f hf', ho'.2 i f hf, hc2]
  refine Or.inr ⟨π₀, π'', hπ₀, ho₀, ho'', ?_⟩
  rcases hb with rfl | hb
  · exact hs''
  · exact isInUnitBallOf_trans hb hs''

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end SameChartBall

section GenericDynamics

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def UnderPointMemLevelSix (Z : GaussExtension Y) : Prop :=
  ∀ π Q₀, IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π → Z.LiesUnder π Q₀ → Q₀ ∈ X.Lev 6

def IsOverOfGenericConjugate (Z : GaussExtension Y) : Prop := ∀ P s, IsConjugateOfIdentity Z P → IsGenericParam Z P s → IsConjugateOverChartPoint Z (thetaMap Z true s P)

def IsOverOfGenericIsOver (Z : GaussExtension Y) : Prop := ∀ Q c, IsConjugateOverChartPoint Z Q → IsGenericParam Z Q c → IsConjugateOverChartPoint Z (thetaMap Z true c Q)

def ExistsCommonGenericTranslate (Z : GaussExtension Y) : Prop := ∀ P s s', IsConjugateOfIdentity Z P → IsGenericParam Z P s → IsGenericParam Z P s' → ∃ t, IsGenericParam Z P t ∧
  IsGenericParam Z (thetaMap Z true s P) (t - s) ∧ IsGenericParam Z (thetaMap Z true s' P) (t - s') ∧ IsGenericParam Z (thetaMap Z true t P) (s - t)

def GaussStableMapsInto (Z : GaussExtension Y) : Prop := ∀ Q c c' Q', IsConjugateOverChartPoint Z Q → IsGenericParam Z Q c → (∀ i, ‖(c - c') i‖₊ * Y.ru < 1) →
  SameChartBall Z Q Q' → SameChartBall Z (thetaMap Z true c Q) (thetaMap Z true c' Q')

def GaussStableMapsOnto (Z : GaussExtension Y) : Prop := ∀ Q c c' Q'', IsConjugateOverChartPoint Z Q → IsGenericParam Z Q c → (∀ i, ‖(c - c') i‖₊ * Y.ru < 1) →
  SameChartBall Z (thetaMap Z true c Q) Q'' → ∃ Q', SameChartBall Z Q Q' ∧ thetaMap Z true c' Q' = Q''

def GenericDynamicsOfHyps : Prop := ∀ (Z : GaussExtension Y), IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → Z.LiftsCloseMoves →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) →
  ExistsCommonGenericTranslate Z ∧ GaussStableMapsInto Z ∧ GaussStableMapsOnto Z

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end GenericDynamics

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem norm_map_eq_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {B : Subalgebra k Ω} (hRB : C.R ≤ B)
    (hinv : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ B) (π : B →ₐ[k] Ω) (hle : ∀ f : B, ‖π f‖ ≤ 1)
    (hπx : ∀ i (f : B), (f : Ω) = C.x i → ‖π f‖ = ‖C.x i‖) (f : B) (hf : C.IsMonomial (f : Ω)) :
    ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, heR, he1, α, hfe⟩ := hf
  have hx0 := C.monomialCoords_ne_zero
  let Xb : Fin C.r → B := fun i => ⟨C.x i, hRB (C.x_mem i).1⟩
  let U : B := ∏ i, Xb i ^ (α i).toNat
  let V : B := ∏ i, Xb i ^ (-α i).toNat
  let E : B := ⟨e, hRB heR⟩
  have he1' : ‖e‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) he1; simpa [normValuation_apply] using this
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he1'; exact zero_ne_one he1'
  have hE : ‖π E‖ = 1 := by
    have hi := hinv e heR he1'
    have hm : E * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [E, he0])
    have h1 := congrArg (fun z => ‖π z‖) hm
    simp only [map_mul, norm_mul, map_one, norm_one] at h1
    have a1 := hle E
    have a2 := hle ⟨_, hi⟩
    by_contra hne
    have hlt : ‖π E‖ < 1 := lt_of_le_of_ne a1 hne
    have : ‖π E‖ * ‖π ⟨_, hi⟩‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) a2) hlt
    exact absurd h1 (ne_of_lt this)
  have hXn : ∀ i, ‖π (Xb i)‖ = ‖C.x i‖ := fun i => hπx i (Xb i) rfl
  have hU : ‖π U‖ = ‖(U : Ω)‖ := by
    simp only [U, map_prod, map_pow, norm_prod, norm_pow, hXn, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow, Xb]
  have hV : ‖π V‖ = ‖(V : Ω)‖ := by
    simp only [V, map_prod, map_pow, norm_prod, norm_pow, hXn, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow, Xb]
  have hV0 : (V : Ω) ≠ 0 := by
    simp only [V, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, Xb]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  have key : f * V = E * U := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, U, V, E, Xb, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [hfe, LaurentMonomial.prod_zpow_eq_div _ hx0 α]
    rw [mul_assoc, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  have k1 := congrArg (fun z => ‖π z‖) key
  have k2 := congrArg (fun z : B => ‖(z : Ω)‖) key
  simp only [map_mul, norm_mul, Subalgebra.coe_mul] at k1 k2
  rw [hE, hU, hV, one_mul] at k1
  rw [show ‖((E : B) : Ω)‖ = 1 from he1', one_mul] at k2
  have hVn : 0 < ‖(V : Ω)‖ := norm_pos_iff.2 hV0
  have := k1.trans k2.symm
  exact mul_right_cancel₀ hVn.ne' this

theorem variables_mem_centerSubalgebraAdjoin (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ centerSubalgebraSupAdjoin Z.R₁ a := by
  refine centerRing_chart_le_centerSubalgebraAdjoin Z (Z.den.1 ?_)
  rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩
  · rw [h]
    refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩, ?_, extendedPoint_gaussVariable Z⟩
    exact (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  · rw [h]
    refine ⟨⟨Z.b l, gaussVars_mem_adjoinTuple Z l⟩, ?_, Z.Qb_b l _ rfl⟩
    exact (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

theorem variables_isMonomial (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : Z.R₁.IsMonomial (allGaussVars Z i) := by
  rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩
  · rw [h]; exact Z.mono.1
  · rw [h]; exact Z.mono.2 l

theorem norm_point_snd_eq_norm_variables (Z : GaussExtension Y) (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (P : Point Z)
    (h : LiesOver Z π P) (i : Fin (Z.m + 1)) : ‖P.2 i‖ = ‖allGaussVars Z i‖ := by
  rw [← h.2 i ⟨allGaussVars Z i, variables_mem_centerSubalgebraAdjoin Z i⟩ rfl]
  exact norm_map_eq_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 _ (variables_isMonomial Z i)

theorem mem_levelSet_six_of_sameChartBall (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (hL : UnderPointMemLevelSix Z) (Q Q' : Point Z) (hQ : IsConjugateOverChartPoint Z Q)
    (h : SameChartBall Z Q Q') : Q' ∈ levelSet Z 6 := by
  have : ∃ π, IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π ∧ LiesOver Z π Q' := by
    rcases h with rfl | ⟨π, π', hπ, -, ho', hs⟩
    · exact exists_isCentredPoint_liesOver_of_isConjugateOverChartPoint hB Z Q hQ
    · exact ⟨π', isCentredPoint_of_isInUnitBallOf hπ hs, ho'⟩
  obtain ⟨π, hπ, ho⟩ := this
  exact ⟨hL π Q'.1 hπ ho.1, norm_point_snd_eq_norm_variables Z π hπ Q' ho⟩
