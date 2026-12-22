module

public import Desingularization.LogResolution.StableChartRefinement.NormalizedParameterBounds
public import Desingularization.LogResolution.StableChartRefinement.NearnessInHenselization
public import Desingularization.LogResolution.StableChartRefinement.DenseValueGroup
public import Desingularization.LogResolution.StableChartRefinement.GenericSolutionPredicates

@[expose] public section

section LetterMoveRestriction

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem restrictToCenterSubring_eq_comp_restrictPoint (P : adjoinTuple K a →ₐ[k] Ω) (j : Ω ≃ₐ[k] Ω) (hjP : ∀ f : adjoinTuple K a, j f = P f) :
    restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (P.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X))) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂)) := by
  ext r
  show P ⟨((r : K) : Ω), _⟩ = j ((r : K) : Ω)
  rw [← hjP]

theorem letterMove_eq_comp_point (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y)
    (S : Subalgebra k Ω) (h1S : centerSubalgebraSupAdjoin X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (P : adjoinTuple K a →ₐ[k] Ω) (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) (hPa : ∀ i, P ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ w, ‖j w‖ = ‖w‖) (hjP : ∀ f : adjoinTuple K a, j f = P f)
    (z : Fin X.e → Ω) (hjz : ∀ i, j (normalizedParameter Y i) = z i) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) :
    X.mΘ true z ((P.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X))).comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart)) =
      ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h1S) := by
  set π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω := P.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X)) with hπ₂def
  have hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂ := isCentredPoint_of_norm_eq hB ha X.C₂ π₂ (fun f => hP _)
  have hlev : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) ∈ X.Lev 1 :=
    pointLevel_subset_of_le X (by norm_num) (X.lev_top centerSubalgebraAdjoin_firstChart_le_secondChart π₂ hπ₂)
  have hmeq := (X.mΘ_eq centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X) (secondChart_centerRing_le_centerSubalgebraAdjoin X) π₂ hπ₂).1 true z hz
  rw [restrictToCenterSubring_eq_comp_restrictPoint P j hjP] at hmeq
  have hσ : (fun i => ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂)) X.ν₂ * z i) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ (fun i => ((X.ν₂ : K) : Ω) * normalizedParameter Y i) := by
    funext i
    simp only [RingHom.comp_apply, Function.comp_apply, map_mul]
    rw [← hjz i]; rfl
  rw [hσ, ← comp_evalPoint] at hmeq
  apply algHom_ext_firstChart X
  · intro f hf
    have hfK : f ∈ K := mem_of_mem_centerRing X.C₁ hf
    let b : centerSubring X.C₁ := ⟨⟨f, hfK⟩, hf⟩
    have key := congrArg (fun φ : centerSubring X.C₁ →+* Ω => φ b) hmeq
    rw [secondPointMap_comp_isometry X true _ hj _ (isAdmissible_evalPoint_restrictPoint X _ (norm_secondScale_mul_normalizedParameter_le_one Y)) b] at key
    let f' : adjoinTuple K ![Y.u] := IntermediateField.inclusion le_sup_left ⟨f, hfK⟩
    rw [hT b f' rfl] at key
    have e1 : X.mΘ true z (π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart)) ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ =
        restrictToCenterSubring X.C₁ (centerRing_firstChart_le_centerSubalgebraAdjoin X) (X.mΘ true z (π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart))) b := rfl
    rw [e1, key]
    show j (Y.Q f') = j (π ⟨f, h1S (centerRing_firstChart_le_centerSubalgebraAdjoin X hf)⟩)
    rw [hπ.2.1 f' ⟨f, h1S (centerRing_firstChart_le_centerSubalgebraAdjoin X hf)⟩ (centerRing_firstChart_le_secondChart X hf) rfl]
  · intro i
    have h1 := ((X.moves_apply_eq_of_mem_pointLevel_one _ hlev i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ rfl).1 true z hz)
    rw [h1]
    show P ⟨a i, _⟩ = j (π ⟨a i, h1S (apply_mem_centerSubalgebraAdjoin X.C₁ i)⟩)
    rw [hπ.2.2 i _ rfl, hjP ⟨a i, apply_mem_adjoinTuple i⟩, hPa]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end LetterMoveRestriction

section LetterFamilyMoveCancellation

section ExtensionOfClosePoints

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartPointTower Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem extendsOfClose (hB : IsLargeHahnField k Ω) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hga : IsGaussTuple (normValuation Ω) K.val a 1) : ExtendsOfClose X := by
  intro P hP W hW
  rw [X.close_def] at hW
  obtain ⟨hW1, hW2, hW3⟩ := hW
  have hw : Henselization.IsTrivialOn k Ω (normValuation Ω) := DenseValueGroup.isTrivialOn_of_isLargeHahnField hB
  have hK : X.C₁.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_centerRing X.C₁ hf
  set PK : K →ₐ[k] Ω := P.comp (baseInclusion K a) with hPKdef
  set WR : X.C₁.R →ₐ[k] Ω := W.comp (Subalgebra.inclusion (centerRing_firstChart_le_centerSubalgebraAdjoin X)) with hWRdef
  have hPKn : ∀ f : K, ‖PK f‖ = ‖(f : Ω)‖ := fun f => hP _
  have hPK : ∀ f : K, normValuation Ω (PK f) = normValuation Ω f := fun f => by
    rw [ChartDynamics.GaussStableDynamics.normValuation_apply, ChartDynamics.GaussStableDynamics.normValuation_apply]; ext; exact hPKn f
  have hNear : Desingularization.LogResolution.LocalUniformizationCharts.IsNear (normValuation Ω) X.C₁ (PK.comp (Subalgebra.inclusion hK)) WR X.θ := by
    obtain ⟨θu, hθu, hW1⟩ := hW1
    refine ⟨⟨θu.toNNReal, Real.toNNReal_lt_one.2 hθu, fun f => ?_⟩, fun i f m hf hm => ?_⟩
    · have := hW1 ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X f.2⟩
      rw [ChartDynamics.GaussStableDynamics.normValuation_apply]; exact NNReal.coe_le_coe.1 (this.trans (Real.le_coe_toNNReal θu))
    · have h2 := hW2 i ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X f.2⟩ hf
      rw [ChartDynamics.GaussStableDynamics.normValuation_apply, ChartDynamics.GaussStableDynamics.normValuation_apply]
      have hm' : ‖(PK.comp (Subalgebra.inclusion hK)) m‖₊ = ‖X.C₁.logNormalizer i‖₊ := by
        have := hPKn ⟨m, hK m.2⟩
        rw [← hm]
        show ‖PK ⟨m, hK m.2⟩‖₊ = ‖(m : Ω)‖₊
        exact NNReal.eq this
      rw [hm']; exact h2
  have he := (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hw) κg K hE X.C₁ X.G₁
  have he1 : X.C₁.infLogJacobianNorm ≤ 1 := he.1
  have hθ := X.θ_lt
  have hδ : X.θ < X.C₁.infLogJacobianNorm ^ 2 :=
    lt_of_lt_of_le hθ (pow_le_pow_of_le_one zero_le he1 (by norm_num))
  obtain ⟨Q', hQ'1, hQ'2⟩ := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.existsExtensionOfNearPoint_of_isTrivialOn hw κg K hE X.C₁ X.G₁ hK Ω (normValuation Ω) NormValuationCompleteness.isCompleteValuation_normValuation PK WR X.θ hPK hNear hδ
  have hε0 : 0 < X.C₁.infLogJacobianNorm := by
    by_contra h0
    have : X.C₁.infLogJacobianNorm = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [this] at hθ; simp at hθ
  have hθε : X.θ < X.C₁.infLogJacobianNorm :=
    lt_of_lt_of_le hθ (pow_le_of_le_one zero_le he1 (by norm_num))
  set ε : ℝ := (X.C₁.infLogJacobianNorm : ℝ) with hεdef
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hθ' : (X.θ : ℝ) / ε < 1 := by
    rw [div_lt_one hε0']; exact_mod_cast hθε
  have hnear : ∀ f : K, ‖Q' f - PK f‖ ≤ (X.θ / ε) * ‖PK f‖ := fun f => by
    have h := hQ'2 f
    rw [ChartDynamics.GaussStableDynamics.normValuation_apply, ChartDynamics.GaussStableDynamics.normValuation_apply] at h
    have h' : ‖Q' f - PK f‖ * ε ≤ X.θ * ‖PK f‖ := by exact_mod_cast h
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0']; exact h'
  have hsg : Desingularization.AbsorbingWords.SameGraded PK Q' := fun f hf => by
    have hpos : 0 < ‖PK f‖ := by rw [hPKn]; exact norm_pos_iff.2 (by simpa using hf)
    exact lt_of_le_of_lt (hnear f) (mul_lt_of_lt_one_left hpos hθ')
  have hQ'n : ∀ f : K, ‖Q' f‖ = ‖(f : Ω)‖ := fun f => by rw [hsg.norm_eq, hPKn]
  have hGP := isGaussTuple_comp_of_isometry (le_sup_left : K ≤ adjoinTuple K a) (Desingularization.LogResolution.AdditiveWords.GaussExtension.mem_adjoinTuple K a) hga P hP
  have hGQ := isGaussTuple_of_sameGraded hsg hGP
  obtain ⟨P₁, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (Desingularization.LogResolution.AdditiveWords.GaussExtension.mem_adjoinTuple K a) le_rfl
    (fun _ => one_pos) hga hQ'n hGQ
  have hP₁K : IsNear (P.comp (baseInclusion K a)) (P₁.comp (baseInclusion K a)) :=
    ⟨X.θ / ε, hθ', fun f => by
      show ‖P₁ (baseInclusion K a f) - PK f‖ ≤ _
      rw [show P₁ (baseInclusion K a f) = Q' f from h1 f]; exact hnear f⟩
  obtain ⟨θ'', hθ'', hfin⟩ := exists_lt_one_norm_sub_le_of_nearK hga (χ₁ := P) (χ₂ := P₁) hP (fun i => (h2 i).symm) hP₁K
  refine ⟨P₁, fun f => ?_, fun x hx => ?_⟩
  · have e := algHom_ext_firstChart X (P₁.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X))) W (fun g hg => ?_) (fun i => ?_)
    · exact congrArg (fun φ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω => φ f) e
    · show P₁ ⟨g, _⟩ = W ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hg⟩
      have := h1 ⟨g, mem_of_mem_centerRing X.C₁ hg⟩
      have e2 := hQ'1 ⟨g, hg⟩
      exact this.trans e2
    · show P₁ ⟨a i, _⟩ = W ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩
      rw [hW3 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ rfl]
      exact h2 i
  · have hpos : 0 < ‖(x : Ω)‖ := norm_pos_iff.2 (by simpa using hx)
    rw [hP]
    exact lt_of_le_of_lt (hfin x) (mul_lt_of_lt_one_left hpos hθ'')

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end ExtensionOfClosePoints

section LocalHenselizationOfCharts

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem centerSubalgebraAdjoin_secondChart_le_localHenselization (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω} (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) :
    centerSubalgebraSupAdjoin X.C₂ a ≤ S := fun z hz => by
  rw [← SetLike.mem_coe, hS]
  exact LocalHenselization.mem_localHenselization (fun c hc => centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X (mem_centerRing_of_isCenterOfFiniteType X.G₁ c hc))) hz

theorem centerSubalgebraAdjoin_firstChart_le_localHenselization (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω} (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) :
    centerSubalgebraSupAdjoin X.C₁ a ≤ S := centerSubalgebraAdjoin_firstChart_le_secondChart.trans (centerSubalgebraAdjoin_secondChart_le_localHenselization X hS)

theorem norm_le_one_of_mem_localHenselization (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (f : S) : ‖(f : Ω)‖ ≤ 1 := by
  have hf : (f : Ω) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) := by
    rw [← hS]
    exact f.2
  exact (NormValuationCompleteness.norm_le_one_and_exists_close_of_mem_localHenselization (norm_le_one_of_mem_centerSubalgebraAdjoin hB ha X.C₂) hf).1

theorem isCentredPoint_val_localHenselization (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) : IsCentredPoint S X.C₂.x S.val :=
  ⟨fun f => ⟨norm_le_one_of_mem_localHenselization hB ha X hS f, id⟩, fun i f hf => by simp [hf]⟩

theorem isCentredPoint_comp_algEquiv {B : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : B →ₐ[k] Ω} (hπ : IsCentredPoint B x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ w, ‖j w‖ = ‖w‖) : IsCentredPoint B x ((j : Ω →ₐ[k] Ω).comp π) :=
  ⟨fun f => by simpa [hj] using hπ.1 f, fun i f hf => by simpa [hj] using hπ.2 i f hf⟩

theorem familyMove_val_eq_toAlgEquiv (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (b : Bool) (t : Fin n) :
    X.mφ b t (S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS))) =
      ((((if b then (FF t).g else (FF t).g.symm) : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val).comp
        (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X)) := by
  have hmeq := X.mφ_eq S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS S.val (isCentredPoint_val_localHenselization hB ha X hS) b t
  apply algHom_ext_firstChart X
  · intro f hf
    have hmem : (if b then (FF t).g else (FF t).g.symm) f ∈ S := by
      rw [← SetLike.mem_coe, hS]
      cases b
      · exact (X.g_mem t f hf).2
      · exact (X.g_mem t f hf).1
    rw [hmeq ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ ⟨_, hmem⟩ rfl]
    rfl
  · intro i
    have hmem : a i ∈ S := centerSubalgebraAdjoin_firstChart_le_localHenselization X hS (apply_mem_centerSubalgebraAdjoin X.C₁ i)
    rw [hmeq ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, hmem⟩ (ChartPointTower.IsometricLetterExtension.toAlgEquiv_ite_symm_apply_tuple (FF t) b i).symm]
    show a i = (if b then (FF t).g else (FF t).g.symm) (a i)
    exact (ChartPointTower.IsometricLetterExtension.toAlgEquiv_ite_symm_apply_tuple (FF t) b i).symm

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end LocalHenselizationOfCharts

section FamilyLetterMoveChain

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem subalgebra_val_comp_inclusion {A B : Subalgebra k Ω} (h : A ≤ B) : B.val.comp (Subalgebra.inclusion h) = A.val :=
  AlgHom.ext fun _ => rfl

theorem intermediateField_val_comp_inclusion {A : Subalgebra k Ω} {L : IntermediateField k Ω} (h : A ≤ L.toSubalgebra) :
    L.val.comp (Subalgebra.inclusion h) = A.val :=
  AlgHom.ext fun _ => rfl

theorem algHom_eq_comp_inclusion_inclusion {A B : Subalgebra k Ω} {L : IntermediateField k Ω} (hAB : A ≤ B) (hBL : B ≤ L.toSubalgebra)
    (P : L →ₐ[k] Ω) (W : A →ₐ[k] Ω) (h : ∀ f : A, P ⟨f, hBL (hAB f.2)⟩ = W f) :
    W = (P.comp (Subalgebra.inclusion hBL)).comp (Subalgebra.inclusion hAB) :=
  AlgHom.ext fun f => (h f).symm

theorem val_comp_mem_pointLevel_six (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) :
    S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)) ∈ X.Lev 6 := by
  have h := X.lev_top centerSubalgebraAdjoin_firstChart_le_secondChart (centerSubalgebraSupAdjoin X.C₂ a).val (isCentredPoint_of_norm_eq hB ha X.C₂ _ (fun _ => rfl))
  rw [subalgebra_val_comp_inclusion] at h
  rw [subalgebra_val_comp_inclusion]; exact h

theorem norm_apply_eq_of_norm_sub_lt {L : IntermediateField k Ω} {P Q : L →ₐ[k] Ω} (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖)
    (h : ∀ x : L, x ≠ 0 → ‖Q x - P x‖ < ‖P x‖) : ∀ x, ‖Q x‖ = ‖(x : Ω)‖ := by
  have hsg : Desingularization.AbsorbingWords.SameGraded P Q := h
  intro x; rw [hsg.norm_eq, hP]

theorem familyMove_letterMove_chain_eq (X : ChartTower p K a FF ℓA) (t : Fin n) (P0 : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP6 : P0 ∈ X.Lev 6)
    (s z : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) :
    X.mφ true t (X.mΘ true z (X.mΘ false z (X.mφ false t (X.mΘ true s (X.mφ true t P0))))) =
      X.mΘ true s (X.mφ true t P0) := by
  have hZ1 : X.mφ true t P0 ∈ X.Lev 5 := (X.m_lev 5 (by norm_num) P0 hP6).2.1 true t
  have hZ2 : X.mΘ true s (X.mφ true t P0) ∈ X.Lev 4 := (X.m_lev 4 (by norm_num) _ hZ1).1 true s hs
  have hZ3 : X.mφ false t (X.mΘ true s (X.mφ true t P0)) ∈ X.Lev 3 := (X.m_lev 3 (by norm_num) _ hZ2).2.1 false t
  have e1 := (X.m_inv _ (pointLevel_subset_of_le X (by norm_num) hZ3) false).1 z hz
  have e2 := (X.m_inv _ (pointLevel_subset_of_le X (by norm_num) hZ2) false).2 t
  simp only [Bool.not_false] at e1 e2
  rw [e1]; exact e2

theorem letterMove_normalizedParameter_eq_comp_of_isClose (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹))
    (S : Subalgebra k Ω) (h1S : centerSubalgebraSupAdjoin X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (P0 W : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP0 : P0 = ((adjoinTuple K a).val).comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X)))
    (hk : X.Close P0 W) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧
      X.mΘ true (normalizedParameter Y) W = ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h1S) := by
  have hr : ∀ _ : Fin X.e, (0 : ℝ≥0) < Y.ru⁻¹ := fun _ => inv_pos.2 Y.ru_pos
  subst hP0
  obtain ⟨P₁, hP₁W, hP₁sg⟩ := hE (adjoinTuple K a).val (fun _ => rfl) W hk
  have hP₁ := norm_apply_eq_of_norm_sub_lt (fun _ => rfl) hP₁sg
  have hcl := (X.close_def _ W).1 hk
  have hP₁a : ∀ i, P₁ ⟨a i, apply_mem_adjoinTuple i⟩ = a i := fun i => by
    rw [hP₁W ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩, hcl.2.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ rfl]; rfl
  obtain ⟨j₁, hj₁, hj₁P, hj₁z⟩ := exists_algEquiv_extend_of_isGaussTuple hB htr P₁ hP₁ (normalizedParameter Y) (normalizedParameter Y) _ hr hsG
    (isGaussTuple_of_sameGraded (P := (adjoinTuple K a).val) hP₁sg hsG)
  have eW := algHom_eq_comp_inclusion_inclusion centerSubalgebraAdjoin_firstChart_le_secondChart (centerSubalgebraAdjoin_le_adjoinTuple X) P₁ W (fun f => hP₁W f)
  refine ⟨j₁, hj₁, ?_⟩
  rw [eW]
  exact letterMove_eq_comp_point hB ha Y hT S h1S π hπ P₁ hP₁ hP₁a j₁ hj₁ hj₁P (normalizedParameter Y) hj₁z (nnnorm_normalizedParameter_le_radius Y)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end FamilyLetterMoveChain

section LetterFamilyMoveComposition

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem letterMove_familyMove_eq_comp (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) (t : Fin n)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (s : Fin X.e → Ω) (hsρ : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (hsG' : IsGaussTuple (normValuation Ω) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) s (fun _ => Y.ru⁻¹)) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧
      X.mΘ true s (X.mφ true t (S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)))) =
        ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)) := by
  have hr : ∀ _ : Fin X.e, (0 : ℝ≥0) < Y.ru⁻¹ := fun _ => inv_pos.2 Y.ru_pos
  have hP₂ : ∀ x : adjoinTuple K a, ‖(((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) x‖ = ‖(x : Ω)‖ :=
    fun x => (FF t).iso _
  have hP₂a : ∀ i, (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) ⟨a i, apply_mem_adjoinTuple i⟩ = a i :=
    fun i => (FF t).apply_param_eq i
  obtain ⟨j₂, hj₂, hj₂P, hj₂z⟩ := exists_algEquiv_extend_of_isGaussTuple hB htr _ hP₂ (normalizedParameter Y) s _ hr hsG hsG'
  have e1 := familyMove_val_eq_toAlgEquiv hB ha X hS true t
  have e2 := algHom_eq_comp_inclusion_inclusion centerSubalgebraAdjoin_firstChart_le_secondChart (centerSubalgebraAdjoin_le_adjoinTuple X) (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val)
    (X.mφ true t (S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)))) (fun f => by rw [e1]; rfl)
  refine ⟨j₂, hj₂, ?_⟩
  rw [e2]
  exact letterMove_eq_comp_point hB ha Y hT S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ _ hP₂ hP₂a j₂ hj₂ hj₂P s hj₂z hsρ

theorem norm_apply_toAlgEquiv_eq (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X) (hsol : ExistsGenericSolution Y)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) (t : Fin n)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (q : centerSubalgebraSupAdjoin X.C₁ a) (f' : S) (hf' : (f' : Ω) = (FF t).g q) :
    ‖π f'‖ = ‖π (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) q)‖ := by
  obtain ⟨s, hs0, hsρ, hsG'⟩ := hsol t
  have hP6 := val_comp_mem_pointLevel_six hB ha X hS
  have hP5 := pointLevel_subset_of_le X (by norm_num : 5 ≤ 6) hP6
  have hPsi := (X.psi_def S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS S.val (isCentredPoint_val_localHenselization hB ha X hS) t s (normalizedParameter Y) id (fun _ => rfl)).1 hs0
  have hk := X.close_k _ hP5 t s (normalizedParameter Y) hsρ (nnnorm_normalizedParameter_le_radius Y) hPsi
  have eP0 : S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)) =
      ((adjoinTuple K a).val).comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X)) := by
    rw [subalgebra_val_comp_inclusion, intermediateField_val_comp_inclusion]
  obtain ⟨j₁, hj₁, hL⟩ := letterMove_normalizedParameter_eq_comp_of_isClose hB htr ha Y hT hE hsG S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ _ _ eP0 hk
  obtain ⟨j₂, hj₂, hR⟩ := letterMove_familyMove_eq_comp hB htr ha Y hT hsG t S hS π hπ s hsρ hsG'
  have hch := familyMove_letterMove_chain_eq X t _ hP6 s (normalizedParameter Y) hsρ (nnnorm_normalizedParameter_le_radius Y)
  rw [hL, hR] at hch
  have hmeq := X.mφ_eq S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS ((j₁ : Ω →ₐ[k] Ω).comp π) (isCentredPoint_comp_algEquiv hπ.1 j₁ hj₁) true t q f' hf'
  rw [hch] at hmeq
  have hn := congrArg (fun z : Ω => ‖z‖) hmeq
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj₁, hj₂] at hn
  exact hn.symm

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end LetterFamilyMoveComposition

section LetterFamilyMoveCancellation

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem letterMove_familyMove_cancel (X : ChartTower p K a FF ℓA) (t : Fin n) (P0 : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP6 : P0 ∈ X.Lev 6)
    (z σ : Fin X.e → Ω) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) (hσ : ∀ i, ‖σ i‖₊ ≤ X.ρ) :
    X.mΘ true σ (X.mΘ false σ (X.mφ false t (X.mΘ true z (X.mφ true t (X.mφ false t P0))))) =
      X.mφ false t (X.mΘ true z P0) := by
  have e0 := (X.m_inv P0 (pointLevel_subset_of_le X (by norm_num) hP6) false).2 t
  simp only [Bool.not_false] at e0
  rw [e0]
  have hZ1 : X.mΘ true z P0 ∈ X.Lev 5 := (X.m_lev 5 (by norm_num) P0 hP6).1 true z hz
  have hZ2 : X.mφ false t (X.mΘ true z P0) ∈ X.Lev 4 := (X.m_lev 4 (by norm_num) _ hZ1).2.1 false t
  have e1 := (X.m_inv _ (pointLevel_subset_of_le X (by norm_num) hZ2) false).1 σ hσ
  simp only [Bool.not_false] at e1
  exact e1

theorem letterMove_eq_comp_of_isClose (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹))
    (S : Subalgebra k Ω) (h1S : centerSubalgebraSupAdjoin X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (P : adjoinTuple K a →ₐ[k] Ω) (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) (hPa : ∀ i, P ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (z : Fin X.e → Ω) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) (hPz : IsGaussTuple (normValuation Ω) P z (fun _ => Y.ru⁻¹))
    (P0 W : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP0 : P0 = P.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X)))
    (hk : X.Close P0 W) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧
      X.mΘ true z W = ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h1S) := by
  have hr : ∀ _ : Fin X.e, (0 : ℝ≥0) < Y.ru⁻¹ := fun _ => inv_pos.2 Y.ru_pos
  subst hP0
  obtain ⟨P₁, hP₁W, hP₁sg⟩ := hE P hP W hk
  have hP₁ := norm_apply_eq_of_norm_sub_lt hP hP₁sg
  have hcl := (X.close_def _ W).1 hk
  have hP₁a : ∀ i, P₁ ⟨a i, apply_mem_adjoinTuple i⟩ = a i := fun i => by
    rw [hP₁W ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩, hcl.2.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ rfl]
    exact hPa i
  obtain ⟨j₁, hj₁, hj₁P, hj₁z⟩ := exists_algEquiv_extend_of_isGaussTuple hB htr P₁ hP₁ (normalizedParameter Y) z _ hr hsG
    (isGaussTuple_of_sameGraded (P := P) hP₁sg hPz)
  have eW := algHom_eq_comp_inclusion_inclusion centerSubalgebraAdjoin_firstChart_le_secondChart (centerSubalgebraAdjoin_le_adjoinTuple X) P₁ W (fun f => hP₁W f)
  refine ⟨j₁, hj₁, ?_⟩
  rw [eW]
  exact letterMove_eq_comp_point hB ha Y hT S h1S π hπ P₁ hP₁ hP₁a j₁ hj₁ hj₁P z hj₁z hz

theorem algEquiv_refl_comp {A : Subalgebra k Ω} (π : A →ₐ[k] Ω) : ((AlgEquiv.refl : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp π = π :=
  AlgHom.ext fun _ => rfl

theorem norm_apply_toAlgEquiv_symm_eq (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X) (hsol : ExistsGenericInverseSolution Y)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) (t : Fin n)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (q : centerSubalgebraSupAdjoin X.C₁ a) (f' : S) (hf' : (f' : Ω) = (FF t).g.symm q) :
    ‖π f'‖ = ‖π (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) q)‖ := by
  obtain ⟨σ, hσ0, hσρ, hσG⟩ := hsol t
  have hP6 := val_comp_mem_pointLevel_six hB ha X hS
  have hR5 : X.mφ false t (S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS))) ∈ X.Lev 5 :=
    (X.m_lev 5 (by norm_num) _ hP6).2.1 false t
  have hPsi := (X.psi_def S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS S.val (isCentredPoint_val_localHenselization hB ha X hS) t (normalizedParameter Y) σ id (fun _ => rfl)).2 hσ0
  have hk := X.close_k _ hR5 t (normalizedParameter Y) σ (nnnorm_normalizedParameter_le_radius Y) hσρ hPsi
  have hP₃ : ∀ x : adjoinTuple K a, ‖(((FF t).g.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val x‖ = ‖(x : Ω)‖ :=
    fun x => ChartPointTower.IsometricLetterExtension.norm_toAlgEquiv_ite_symm_apply (FF t) false _
  have hP₃a : ∀ i, (((FF t).g.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val ⟨a i, apply_mem_adjoinTuple i⟩ = a i :=
    fun i => ChartPointTower.IsometricLetterExtension.toAlgEquiv_ite_symm_apply_tuple (FF t) false i
  have eR0 := familyMove_val_eq_toAlgEquiv hB ha X hS false t
  obtain ⟨j₁, hj₁, hL⟩ := letterMove_eq_comp_of_isClose hB htr ha Y hT hE hsG S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ _ hP₃ hP₃a σ hσρ hσG _ _ eR0 hk
  have eP0 : S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)) =
      ((adjoinTuple K a).val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X))).comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) := by
    rw [subalgebra_val_comp_inclusion, intermediateField_val_comp_inclusion, subalgebra_val_comp_inclusion]
  have hC := letterMove_eq_comp_point hB ha Y hT S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ (adjoinTuple K a).val (fun _ => rfl) (fun _ => rfl)
    AlgEquiv.refl (fun _ => rfl) (fun _ => rfl) (normalizedParameter Y) (fun _ => rfl) (nnnorm_normalizedParameter_le_radius Y)
  rw [← eP0, algEquiv_refl_comp] at hC
  have hch := letterMove_familyMove_cancel X t _ hP6 (normalizedParameter Y) σ (nnnorm_normalizedParameter_le_radius Y) hσρ
  rw [hL, hC] at hch
  have hmeq := X.mφ_eq S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS π hπ.1 false t q f' hf'
  rw [← hch] at hmeq
  have hn := congrArg (fun z : Ω => ‖z‖) hmeq
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj₁] at hn
  exact hn.symm

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end LetterFamilyMoveCancellation

end LetterFamilyMoveCancellation

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem gaussRadius_inv_le_radius (Y : PushedValuation X) : Y.ru⁻¹ ≤ X.ρ := by
  rw [inv_le_iff_one_le_mul₀' Y.ru_pos, mul_comm]
  exact Y.ru_gt.le

theorem existsGenericSolution_of_existsBounded (Y : PushedValuation X) (h1 : ExistsBoundedSolution Y) (h2 : SolutionIsGeneric Y) : ExistsGenericSolution Y := fun t => by
  obtain ⟨s, hs, hb⟩ := h1 t
  exact ⟨s, hs, fun i => (hb i).trans (gaussRadius_inv_le_radius Y), h2 t s hs hb⟩

theorem existsGenericInverseSolution_of_existsBounded (Y : PushedValuation X) (h1 : ExistsBoundedInverseSolution Y) (h2 : InverseSolutionIsGeneric Y) : ExistsGenericInverseSolution Y := fun t => by
  obtain ⟨s, hs, hb⟩ := h1 t
  exact ⟨s, hs, fun i => (hb i).trans (gaussRadius_inv_le_radius Y), h2 t s hs hb⟩

theorem exists_eval₂_point_apply_eq_imageOnBase (Y : PushedValuation X) (S : Subalgebra k Ω) (h1S : centerSubalgebraSupAdjoin X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (q : MvPolynomial (Fin N) K) (hq : ∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) :
    ∃ z : centerSubalgebraSupAdjoin X.C₁ a, (z : Ω) = eval₂ (K.val : K →+* Ω) a q ∧
      π (Subalgebra.inclusion h1S z) = eval₂ (imageOnBase Y : K →+* Ω) a q := by
  let cR : (Fin N →₀ ℕ) → centerSubalgebraSupAdjoin X.C₁ a := fun d => ⟨_, centerRing_firstChart_le_centerSubalgebraAdjoin X (hq d)⟩
  let aR : Fin N → centerSubalgebraSupAdjoin X.C₁ a := fun i => ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩
  refine ⟨∑ d ∈ q.support, cR d * ∏ i ∈ d.support, aR i ^ d i, ?_, ?_⟩
  · rw [eval₂_eq]
    simp [cR, aR]
  · have hc : ∀ d, π (Subalgebra.inclusion h1S (cR d)) = imageOnBase Y (q.coeff d) := fun d =>
      hπ.2.1 (IntermediateField.inclusion le_sup_left (q.coeff d)) _ (centerRing_firstChart_le_secondChart X (hq d)) rfl
    have ha' : ∀ i, π (Subalgebra.inclusion h1S (aR i)) = a i := fun i => hπ.2.2 i _ rfl
    rw [eval₂_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_mul, hc, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, ha']

theorem automorphismAndInversePreserveGaussNorm_of_solutions (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X) (hST : ExistsGenericSolution Y) (hGenericSolutionInverse : ExistsGenericInverseSolution Y)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) : AutomorphismAndInversePreserveGaussNorm Y := by
  intro t b S hS π hπ q hq f' hf'
  obtain ⟨z, hz, hπz⟩ := exists_eval₂_point_apply_eq_imageOnBase Y S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ q hq
  rw [← hπz]
  rw [← hz] at hf'
  cases b
  · exact norm_apply_toAlgEquiv_symm_eq hB htr ha Y hT hE hGenericSolutionInverse hsG t S hS π hπ z f' hf'
  · exact norm_apply_toAlgEquiv_eq hB htr ha Y hT hE hST hsG t S hS π hπ z f' hf'

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
