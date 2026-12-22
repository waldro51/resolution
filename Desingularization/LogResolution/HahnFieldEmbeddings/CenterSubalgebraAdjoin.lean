module

public import Desingularization.LogResolution.HahnFieldEmbeddings.LiftedPointCenterRing
public import Desingularization.LogResolution.StableChartRefinement.InvariantHenselizationExistence
public import Desingularization.LogResolution.StableChartRefinement.UniformNearIdentity
public import Desingularization.LogResolution.StableChartRefinement.PointExtensionNear

@[expose] public section

section LiftedPointChartGenerators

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

theorem exists_extendedPoint_mem_of_adjoin_eq (Z : GaussExtension Y) {A₂ : Subalgebra k Ω} {G₂ : Set Ω} (hG : Algebra.adjoin k G₂ = A₂)
    (hGW : ∀ x ∈ G₂, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A) :
    ∀ x ∈ A₂, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A := by
  have hle : A₂ ≤ (A.comap Z.Qb).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    rw [← hG]
    refine Algebra.adjoin_le fun x hx => ?_
    obtain ⟨f, rfl, hf⟩ := hGW x hx
    exact ⟨f, hf, rfl⟩
  intro x hx
  obtain ⟨f, hf, rfl⟩ := hle hx
  exact ⟨f, rfl, hf⟩

theorem containsChartGenerators_of_isLiftedPoint (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (ψ : A →ₐ[k] Ω)
    (hinv : ∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1)
    {A₂ : Subalgebra k Ω} (hA₂ : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂)
    (hW : ∀ x ∈ A₂, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A)
    (hnu : secondChartRingHom Y X.ν₂ / Y.u ∈ A) (hc : ∀ i, Y.c i ∈ A) : ContainsChartGenerators Y A := by
  let β : centerSubring X.C₂ →+* Ω :=
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →+* Ω).comp
      (((IntermediateField.inclusion (le_adjoinTuple_gaussVariable_gaussVars Z)) : K →+* adjoinTuple (adjoinTuple K ![Y.u]) Z.b).comp (centerSubring X.C₂).subtype)
  have hβ : ∀ r : centerSubring X.C₂, β r = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
    refine ringHom_eq_of_isCentredPoint_of_eqOn_firstChart π₂ hπ₂ β (fun r hr => ?_)
    have e1 := hP₀.1 ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ ⟨_, centerRing_firstChart_le_centerSubalgebraAdjoin X hr⟩ ⟨_, hϑS ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ hr⟩ hr rfl rfl
    rw [← hπ₂P] at e1
    exact e1.symm
  refine ⟨fun r => ?_, hnu, hc⟩
  have hr : ((r : K) : Ω) ∈ centerLocalization (normValuation Ω) A₂ := by rw [← hA₂]; exact r.2
  obtain ⟨g₀, hg₀, h₀, hh₀, h1, e⟩ := hr
  obtain ⟨fg, rfl, hfg⟩ := hW g₀ hg₀
  obtain ⟨fh, rfl, hfh⟩ := hW h₀ hh₀
  have hh1 : ‖(fh : Ω)‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1; simpa [normValuation_apply] using this
  have hfh0 : fh ≠ 0 := fun h0 => by rw [h0] at hh1; simp at hh1
  have hhC : (fh : Ω) ∈ X.C₂.R := by
    show (fh : Ω) ∈ (X.C₂.R : Set Ω); rw [hA₂]; exact ⟨fh, hh₀, 1, one_mem _, by simp, by simp⟩
  have hψh : ψ ⟨Z.Qb fh, hfh⟩ = π₂ ⟨(fh : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X hhC⟩ := by
    rw [hψQb fh _ rfl]
    exact hβ (toCenterSubring hhC)
  have hn : ‖ψ ⟨Z.Qb fh, hfh⟩‖ = 1 := by rw [hψh]; exact norm_isCentredPoint_apply_eq_one_of_norm_eq_one π₂ hπ₂ hhC hh1
  have hi := hinv ⟨Z.Qb fh, hfh⟩ hn
  have e2 : secondChartRingHom Y r = Z.Qb fg * (Z.Qb fh)⁻¹ := by
    rw [secondChartRingHom_eq_extendedPoint Z r, ← map_inv₀, ← map_mul]
    congr 1
    apply Subtype.ext
    show ((r : K) : Ω) = (fg : Ω) * ((fh⁻¹ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω)
    rw [e]; simp [div_eq_mul_inv]
  rw [e2]
  exact mul_mem hfg hi

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end LiftedPointChartGenerators

section ChartGeneratorSet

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

def generatorSet (Z : GaussExtension Y) (G₁ T : Set Ω) : Set Ω :=
  {y | ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ G₁ ∧ Z.Qb f = y} ∪ Set.range (allGaussVars Z) ∪
    Set.range (Fin.append a Y.c) ∪ T

theorem extendedPoint_mem_adjoin_generatorSet (Z : GaussExtension Y) {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ Z.A₁) : Z.Qb f ∈ Algebra.adjoin k (generatorSet Z G₁ T) := by
  have hle : Z.A₁ ≤ ((Algebra.adjoin k (generatorSet Z G₁ T)).comap Z.Qb).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    rw [← hG₁]
    refine Algebra.adjoin_le fun x hx => ?_
    have hxK : x ∈ K := Z.hA₁.1.le_toSubalgebra (hG₁ ▸ Algebra.subset_adjoin hx)
    refine ⟨⟨x, le_adjoinTuple_gaussVariable_gaussVars Z hxK⟩, Algebra.subset_adjoin ?_, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨⟨x, le_adjoinTuple_gaussVariable_gaussVars Z hxK⟩, hx, rfl⟩))
  obtain ⟨f', hf', e⟩ := hle hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem variables_mem_adjoin_generatorSet (Z : GaussExtension Y) (G₁ T : Set Ω) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ Algebra.adjoin k (generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem append_familyParams_mem_adjoin_generatorSet (Z : GaussExtension Y) (G₁ T : Set Ω) (i : Fin (N + X.e)) :
    Fin.append a Y.c i ∈ Algebra.adjoin k (generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mem_adjoin_generatorSet_of_mem (Z : GaussExtension Y) (G₁ T : Set Ω) {t : Ω} (ht : t ∈ T) : t ∈ Algebra.adjoin k (generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inr ht)

variable {A : Subalgebra k Ω}

theorem exists_isPresentedFunction_of_mem_generatorSet [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g)
    (hA : ContainsChartGenerators Y A) (hvA : ∀ i, allGaussVars Z i ∈ A) (hdA : ∀ i, Fin.append a Y.c i ∈ A)
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁)
    (hTrep : ∀ t ∈ T, ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t) :
    ∀ h ∈ generatorSet Z G₁ T, ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h := by
  rintro h (((⟨f, hf, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ht)
  · have hC : (f : Ω) ∈ X.C₁.R := mem_firstChart_centerRing_of_mem_affineModel Z (hG₁ ▸ Algebra.subset_adjoin hf)
    let b : centerSubring X.C₁ := ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₁ hC⟩, hC⟩
    exact ⟨pulledPointFunction hA b, ⟨_, isPresentedFunctionWithResidue_pulledPointFunction Z hA b⟩, (algEquiv_extendedPoint_eq_pulledPointFunction Z hA g hg.2.1 b f rfl).symm⟩
  · exact ⟨fun χ => χ ⟨allGaussVars Z i, hvA i⟩, ⟨_, IsPresentedFunction.const _⟩, (apply_variables_of_isCompatibleAutomorphism Z hg i).symm⟩
  · exact ⟨fun χ => χ ⟨_, hdA i⟩, ⟨_, IsPresentedFunction.const _⟩, (show g (Fin.append a Y.c i) = Fin.append a Y.c i by
      rw [hg.2.1 _ ((le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
        (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩))]
      exact Y.Θp.apply_param_eq i).symm⟩
  · exact hTrep h ht

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end ChartGeneratorSet

section NormOneOnAdjoin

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

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  have e : x = (x - y) + y := by ring
  rw [e, ← hy]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hy]; exact h.ne) |>.trans
    (max_eq_right (by rw [hy]; exact h.le))

variable {A : Subalgebra k Ω}

theorem norm_apply_eq_one_of_mem_adjoin_union_range [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hGH : ExistsRingHomOfPresentedFunctions k Ω)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, allGaussVars Z i ∈ S)
    (hA1 : ∀ f ∈ A, ‖f‖ ≤ 1) (hIC : HasIdentityPrinciple Y.pushedGround A) (hA : ContainsChartGenerators Y A) (hvA : ∀ i, allGaussVars Z i ∈ A)
    (hdA : ∀ i, Fin.append a Y.c i ∈ A) (ψ : A →ₐ[k] Ω) (hAdm : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ : A →+* Ω))
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1)
    (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (thetaMap Z true (shiftedParameter Z j c) P₀))
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁) (hκG : (κg : Set Ω) ⊆ G₁) (hT : T ⊆ Z.R₁.R)
    (hTrep : ∀ t ∈ T, ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t)
    {q : Ω} (hq : q ∈ Algebra.adjoin k (T ∪ Set.range (Fin.append a Y.c)))
    (Fq : (A →+* Ω) → Ω) (z₀ : A) (hFq : IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) Fq z₀) (hFqv : Fq (A.val : A →+* Ω) = g q)
    (hz₀ : ‖ψ z₀‖ = 1)
    (B : Subalgebra k Ω) (σ : B →ₐ[k] Ω)
    (hBdef : B = Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)))
    (hσ1 : ∀ (f : B) (f' : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁ f')
    (hσd : ∀ i (f : B), (f : Ω) = Fin.append a Y.c i → σ f = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (f : B) (hf : (f : Ω) = q) : ‖σ f‖ = 1 := by
  have hsub : (Y.pushedGround : Set Ω) ⊆ generatorSet Z G₁ T := fun y hy => by
    obtain ⟨f, hf, rfl⟩ := (UniformNearness.mem_groundField_iff_exists_extendedPoint Z).1 hy
    exact Or.inl (Or.inl (Or.inl ⟨f, hκG hf, rfl⟩))
  obtain ⟨Γ, -, hΓ⟩ := hGH Y.pushedGround A hA1 hIC g (generatorSet Z G₁ T) (UniformNearness.isUniformlyNearId_of_isCompatibleAutomorphism hg) hsub
    (exists_isPresentedFunction_of_mem_generatorSet Z hg hA hvA hdA hG₁ hTrep) ψ hAdm
  have hΓu : ∀ (h : Algebra.adjoin k (generatorSet Z G₁ T)) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h →
      F (ψ : A →+* Ω) = Γ h := fun h F hF e => (hΓ h).2 F hF e
  have hR : ∀ t (ht : t ∈ Z.R₁.R) (htH : t ∈ Algebra.adjoin k (generatorSet Z G₁ T)),
      Γ ⟨t, htH⟩ = π₁ ⟨t, centerRing_chart_le_centerSubalgebraAdjoin Z ht⟩ := fun t ht htH =>
    algHom_eq_of_mem_chart_centerRing_of_isLiftedPoint hB Z hj hg c ϑ hTh S hϑS hvS hA hvA ψ hψQb hψd P₀ hP₀ π₂ hπ₂ hπ₂P π₁ hπ₁ ho₁ Γ hΓu
      (extendedPoint_mem_adjoin_generatorSet Z hG₁) (variables_mem_adjoin_generatorSet Z G₁ T) ht htH
  have hd : ∀ i, Γ ⟨_, append_familyParams_mem_adjoin_generatorSet Z G₁ T i⟩ = arrowParameterValues Y (constantsAtRatio Z j c) i := by
    intro i
    have e := hΓu ⟨_, append_familyParams_mem_adjoin_generatorSet Z G₁ T i⟩ (fun χ => χ ⟨_, hdA i⟩) ⟨_, IsPresentedFunction.const _⟩
      (show g (Fin.append a Y.c i) = Fin.append a Y.c i by
      rw [hg.2.1 _ ((le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
        (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩))]
      exact Y.Θp.apply_param_eq i).symm
    rw [← e]
    exact hψd i _ rfl
  set B' : Subalgebra k Ω := B ⊓ Algebra.adjoin k (generatorSet Z G₁ T)
  let πσ : B' →ₐ[k] Ω := σ.comp (Subalgebra.inclusion inf_le_left)
  let πΓ : B' →ₐ[k] Ω := Γ.comp (Subalgebra.inclusion inf_le_right)
  have hRB : Z.R₁.R ≤ B := by rw [hBdef]; exact le_sup_left
  have hdB : ∀ i, Fin.append a Y.c i ∈ B := fun i => by
    rw [hBdef]; exact (le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hgen : T ∪ Set.range (Fin.append a Y.c) ⊆ equalizerSubalgebra πσ πΓ := by
    rintro t (ht | ⟨i, rfl⟩)
    · refine (mem_equalizerSubalgebra πσ πΓ).2 ⟨⟨hRB (hT ht), mem_adjoin_generatorSet_of_mem Z G₁ T ht⟩, ?_⟩
      show σ ⟨t, hRB (hT ht)⟩ = Γ ⟨t, mem_adjoin_generatorSet_of_mem Z G₁ T ht⟩
      rw [hσ1 ⟨t, hRB (hT ht)⟩ ⟨t, centerRing_chart_le_centerSubalgebraAdjoin Z (hT ht)⟩ (hT ht) rfl, hR t (hT ht)]
    · refine (mem_equalizerSubalgebra πσ πΓ).2 ⟨⟨hdB i, append_familyParams_mem_adjoin_generatorSet Z G₁ T i⟩, ?_⟩
      show σ ⟨_, hdB i⟩ = Γ ⟨_, append_familyParams_mem_adjoin_generatorSet Z G₁ T i⟩
      rw [hσd i _ rfl, hd i]
  obtain ⟨hqB', eq⟩ := (mem_equalizerSubalgebra πσ πΓ).1 (Algebra.adjoin_le hgen hq)
  have ef : f = ⟨q, hqB'.1⟩ := Subtype.ext hf
  rw [ef]
  change σ ⟨q, hqB'.1⟩ = Γ ⟨q, hqB'.2⟩ at eq
  rw [eq, ← hΓu ⟨q, hqB'.2⟩ Fq ⟨_, hFq⟩ hFqv]
  exact norm_eq_one_of_norm_sub_lt_one hz₀ (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hFq (ψ : A →+* Ω) hAdm).1

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

end NormOneOnAdjoin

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

theorem eval₂_mem_adjoin_union_range (R : Subalgebra k Ω) {M : ℕ} (x : Fin M → Ω) (P : MvPolynomial (Fin M) R)
    (T : Set Ω) (hT : ∀ m ∈ P.support, ((P.coeff m : R) : Ω) ∈ T) :
    eval₂ (R.val : R →+* Ω) x P ∈ Algebra.adjoin k (T ∪ Set.range x) := by
  rw [MvPolynomial.eval₂_eq]
  refine Subalgebra.sum_mem _ fun m hm => ?_
  have hc : ((P.coeff m : R) : Ω) ∈ Algebra.adjoin k (T ∪ Set.range x) :=
    Algebra.subset_adjoin (Set.mem_union_left _ (hT m hm))
  have hx : ∀ i, x i ∈ Algebra.adjoin k (T ∪ Set.range x) := fun i =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)
  exact Subalgebra.mul_mem _ hc (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _)

def extendedPointFun (Z : GaussExtension Y) (x : Ω) : Ω := by
  classical
  exact if hx : x ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b then Z.Qb ⟨x, hx⟩ else 0

theorem extendedPointFun_eq (Z : GaussExtension Y) {x : Ω} (hx : x ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : extendedPointFun Z x = Z.Qb ⟨x, hx⟩ := by
  unfold extendedPointFun
  rw [dif_pos hx]

theorem chart_centerRing_le_centerSubalgebraAdjoin (Z : GaussExtension Y) : Z.R₁.R ≤ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) := fun x hx =>
  ⟨x, (le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c))) hx, 1, one_mem _,
    by simp, by simp⟩

theorem inv_mem_of_norm_eq_one_of_subset {A : Subalgebra k Ω} (ψ : A →ₐ[k] Ω) {U V : Finset Ω} (hVU : V ⊆ U) (hUA : (U : Set Ω) ⊆ A)
    (hψU : ∀ f : A, (f : Ω) ∈ U → ‖(f : Ω)‖ = 1 → ‖ψ f‖ = 1) (hinv : ∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A) :
    ∀ f ∈ V, ‖f‖ = 1 → f⁻¹ ∈ A := fun f hf h1 =>
  hinv ⟨f, hUA (hVU hf)⟩ (hψU ⟨f, hUA (hVU hf)⟩ (hVU hf) h1)

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
